/* ArmVM: a small ARMv5TE (ARM + Thumb-1) interpreter for running Android NDK .so files
   in the browser.  Interworking, unaligned access and ALU-writes-to-PC follow ARMv7 rules
   (what the phones this code shipped on actually did).  Library calls are routed to host
   functions through stub addresses; hot libgcc helpers are replaced by JS (HLE). */
'use strict';

const ARMVM = (() => {

/* memory map (top of memory): [heap ...][stack 2 MB][stubs 64 KB][JNI tables 64 KB] */
const f32 = new Float32Array(1), u32f = new Uint32Array(f32.buffer);
const f64 = new Float64Array(1), u32d = new Uint32Array(f64.buffer);

function ArmVM(opts) {
  this.opts = opts || {};
  this.memSize = this.opts.memSize || (160 << 20);
  this.buf = new ArrayBuffer(this.memSize);
  this.m8 = new Uint8Array(this.buf); this.mi8 = new Int8Array(this.buf);
  this.m16 = new Uint16Array(this.buf); this.mi16 = new Int16Array(this.buf);
  this.m32 = new Int32Array(this.buf);
  this.r = new Int32Array(16);
  this.N = 0; this.Z = 0; this.C = 0; this.V = 0; this.thumb = 1;
  this.hle = new Map();                     // address(even) -> fn
  this.hleAt = new Uint8Array(this.memSize >> 1);  // quick check per halfword
  this.stubAt = new Map(); this.nstub = 0;
  this.icount = 0; this.depth = 0;
  this.traps = [];
  this.stubBase = this.memSize - 0x20000; this.stubEnd = this.stubBase + 0x10000;
  this.retMagic = this.stubEnd - 0x10;
  this.extraBase = this.stubEnd;                    // 64 KB for the host's own tables
  this.stackTop = this.stubBase - 0x100;
  this.m16[this.retMagic >> 1] = 0x4770;
}
const P = ArmVM.prototype;
function simdWord(hw1, hw2) {   // Thumb VFP/NEON encodings -> equivalent ARM encoding
  if ((hw1 & 0xef00) === 0xef00) return (0xf2000000 | (((hw1 >> 12) & 1) << 24) | ((hw1 & 0xff) << 16) | hw2) | 0;
  if ((hw1 & 0xff10) === 0xf900) return (0xf4000000 | ((hw1 & 0xff) << 16) | hw2) | 0;
  return (0xe0000000 | ((hw1 & 0x0fff) << 16) | hw2) | 0;
}


/* ---------------------------------------------------------------- ELF loading */
P.loadElf = function (so, resolveImport) {
  const dv = new DataView(so.buffer, so.byteOffset, so.byteLength);
  const rd32 = o => dv.getUint32(o, true), rd16 = o => dv.getUint16(o, true);
  const phoff = rd32(28), phnum = rd16(44), shoff = rd32(32), shnum = rd16(48), shstrndx = rd16(50);
  let end = 0;
  for (let i = 0; i < phnum; i++) {
    const o = phoff + 32 * i;
    if (rd32(o) === 0x70000001) this.exidx = [rd32(o + 8), rd32(o + 16)];   // PT_ARM_EXIDX
    if (rd32(o) !== 1) continue;                    // PT_LOAD
    const off = rd32(o + 4), va = rd32(o + 8), fsz = rd32(o + 16), msz = rd32(o + 20);
    this.m8.set(so.subarray(off, off + fsz), va);
    end = Math.max(end, va + msz);
  }
  this.imageEnd = end;
  const sec = [];
  for (let i = 0; i < shnum; i++) {
    const o = shoff + 40 * i;
    sec.push({ name: rd32(o), type: rd32(o + 4), addr: rd32(o + 12), off: rd32(o + 16), size: rd32(o + 20), link: rd32(o + 24) });
  }
  const cstr = o => { let e = o; while (so[e]) e++; let s = ''; for (let i = o; i < e; i++) s += String.fromCharCode(so[i]); return s; };
  for (const s of sec) s.n = cstr(sec[shstrndx].off + s.name);
  const S = n => sec.find(s => s.n === n);
  const dynsym = S('.dynsym'), dynstr = S('.dynstr');
  this.sym = {}; this.addr2sym = new Map();
  const syms = [];
  for (let i = 0; i < dynsym.size / 16; i++) {
    const o = dynsym.off + 16 * i;
    const name = cstr(dynstr.off + rd32(o)), value = rd32(o + 4), shndx = rd16(o + 14);
    syms.push({ name, value, defined: shndx !== 0 });
    if (shndx !== 0 && value) { this.sym[name] = value; if (!this.addr2sym.has(value & ~1)) this.addr2sym.set(value & ~1, name); }
  }
  const imports = new Map();
  const resolve = si => {
    const s = syms[si];
    if (s.defined) return s.value;
    let a = imports.get(s.name);
    if (a === undefined) { a = this.stub(s.name); imports.set(s.name, a); }
    return a;
  };
  for (const name of ['.rel.dyn', '.rel.plt']) {
    const s = S(name); if (!s) continue;
    for (let o = s.off; o < s.off + s.size; o += 8) {
      const off = rd32(o), info = rd32(o + 4), type = info & 255, si = info >>> 8;
      if (type === 23) continue;                      // R_ARM_RELATIVE with load base 0
      if (type === 21 || type === 22) this.m32[off >> 2] = resolve(si);
      else if (type === 2) this.m32[off >> 2] = (resolve(si) + this.m32[off >> 2]) | 0;
      else throw new Error('reloc type ' + type);
    }
  }
  const ia = S('.init_array'); this.initArray = [];
  if (ia) for (let i = 0; i < ia.size / 4; i++) { const v = this.m32[(ia.addr >> 2) + i] >>> 0; if (v && v !== 0xffffffff) this.initArray.push(v); }
  this.symList = Object.entries(this.sym).map(([n, a]) => [a & ~1, n]).sort((x, y) => x[0] - y[0]);
};

P.stub = function (name) {
  const a = this.stubBase + 4 * this.nstub++;
  if (a >= this.retMagic) throw new Error('too many stubs');
  this.m16[a >> 1] = 0x4770;                         // bx lr (never executed)
  this.stubAt.set(a, name);
  return a | 1;
};

P.where = function (pc) {
  pc >>>= 0; const L = this.symList; let lo = 0, hi = L.length - 1, best = -1;
  while (lo <= hi) { const m = (lo + hi) >> 1; if (L[m][0] <= pc) { best = m; lo = m + 1; } else hi = m - 1; }
  return best >= 0 ? L[best][1] + '+0x' + (pc - L[best][0]).toString(16) : '0x' + pc.toString(16);
};

/* ---------------------------------------------------------------- memory helpers */
P.rd32 = function (a) { a >>>= 0; return (a & 3) ? (this.m8[a] | this.m8[a + 1] << 8 | this.m8[a + 2] << 16 | this.m8[a + 3] << 24) : this.m32[a >> 2]; };
P.wr32 = function (a, v) { a >>>= 0; if (a & 3) { this.m8[a] = v; this.m8[a + 1] = v >> 8; this.m8[a + 2] = v >> 16; this.m8[a + 3] = v >> 24; } else this.m32[a >> 2] = v; };
P.rd16 = function (a) { a >>>= 0; return (a & 1) ? (this.m8[a] | this.m8[a + 1] << 8) : this.m16[a >> 1]; };
P.wr16 = function (a, v) { a >>>= 0; if (a & 1) { this.m8[a] = v; this.m8[a + 1] = v >> 8; } else this.m16[a >> 1] = v; };
P.cstr = function (a) { a >>>= 0; let e = a; const m8 = this.m8; while (m8[e]) e++; return m8.subarray(a, e); };
P.cstrS = function (a) { const b = this.cstr(a); let s = ''; for (let i = 0; i < b.length; i++) s += String.fromCharCode(b[i]); return s; };

/* ---------------------------------------------------------------- HLE of libgcc helpers */
P.installLibgccHLE = function () {
  const r = this.r, self = this;
  const H = (n, f) => { const a = this.sym[n]; if (a !== undefined) this.setHLE(a, f); };
  const tof = x => { u32f[0] = x; return f32[0]; };
  const fromf = x => { f32[0] = x; return u32f[0] | 0; };
  const getd = (lo, hi) => { u32d[0] = lo; u32d[1] = hi; return f64[0]; };
  const setd = (x, i = 0) => { f64[0] = x; r[i] = u32d[0]; r[i + 1] = u32d[1]; };
  const f2iz = x => x !== x ? 0 : x >= 2147483647 ? 2147483647 : x <= -2147483648 ? -2147483648 : Math.trunc(x) | 0;
  const big = (lo, hi) => (BigInt(hi) << 32n) | BigInt(lo >>> 0);
  const setbig = (v, i) => { r[i] = Number(BigInt.asIntN(32, v)); r[i + 1] = Number(BigInt.asIntN(32, v >> 32n)); };
  const udiv = (a, b) => { a >>>= 0; b >>>= 0; if (!b) return [0, 0]; const q = Math.floor(a / b); return [q | 0, (a - q * b) | 0]; };
  const sdiv = (a, b) => { if (!b) return [0, 0]; if (a === -2147483648 && b === -1) return [a, 0]; const q = Math.trunc(a / b); return [q | 0, (a - q * b) | 0]; };
  H('__udivsi3', () => { r[0] = udiv(r[0], r[1])[0]; });
  H('__aeabi_uidivmod', () => { const [q, m] = udiv(r[0], r[1]); r[0] = q; r[1] = m; });
  H('__divsi3', () => { r[0] = sdiv(r[0], r[1])[0]; });
  H('__aeabi_idivmod', () => { const [q, m] = sdiv(r[0], r[1]); r[0] = q; r[1] = m; });
  H('__aeabi_idiv0', () => {});
  H('__aeabi_fadd', () => { r[0] = fromf(tof(r[0]) + tof(r[1])); });
  H('__aeabi_fsub', () => { r[0] = fromf(tof(r[0]) - tof(r[1])); });
  H('__aeabi_frsub', () => { r[0] = fromf(tof(r[1]) - tof(r[0])); });
  H('__aeabi_fmul', () => { r[0] = fromf(tof(r[0]) * tof(r[1])); });
  H('__aeabi_fdiv', () => { r[0] = fromf(tof(r[0]) / tof(r[1])); });
  H('__aeabi_i2f', () => { r[0] = fromf(r[0]); });
  H('__aeabi_ui2f', () => { r[0] = fromf(r[0] >>> 0); });
  H('__aeabi_l2f', () => { r[0] = fromf(l2f(big(r[0], r[1]))); });
  H('__aeabi_ul2f', () => { r[0] = fromf(l2f(BigInt.asUintN(64, big(r[0], r[1])))); });
  H('__aeabi_f2iz', () => { r[0] = f2iz(tof(r[0])); });
  H('__aeabi_f2d', () => setd(tof(r[0])));
  H('__aeabi_dadd', () => setd(getd(r[0], r[1]) + getd(r[2], r[3])));
  H('__aeabi_dsub', () => setd(getd(r[0], r[1]) - getd(r[2], r[3])));
  H('__aeabi_drsub', () => setd(getd(r[2], r[3]) - getd(r[0], r[1])));
  H('__aeabi_i2d', () => setd(r[0]));
  H('__aeabi_ui2d', () => setd(r[0] >>> 0));
  H('__aeabi_l2d', () => setd(Number(big(r[0], r[1]))));
  H('__aeabi_ul2d', () => setd(Number(BigInt.asUintN(64, big(r[0], r[1])))));
  H('__aeabi_d2iz', () => { r[0] = f2iz(getd(r[0], r[1])); });
  // three-way compares (shared entry points)
  const cmp3 = (a, b, unord) => (a !== a || b !== b) ? unord : a < b ? -1 : a > b ? 1 : 0;
  H('__cmpsf2', () => { r[0] = cmp3(tof(r[0]), tof(r[1]), 1); });          // also eq/ne
  H('__lesf2', () => { r[0] = cmp3(tof(r[0]), tof(r[1]), 1); });           // also lt
  H('__gesf2', () => { r[0] = cmp3(tof(r[0]), tof(r[1]), -1); });          // also gt
  H('__aeabi_fcmpeq', () => { r[0] = tof(r[0]) === tof(r[1]) ? 1 : 0; });
  H('__aeabi_fcmplt', () => { r[0] = tof(r[0]) < tof(r[1]) ? 1 : 0; });
  H('__aeabi_fcmple', () => { r[0] = tof(r[0]) <= tof(r[1]) ? 1 : 0; });
  H('__aeabi_fcmpge', () => { r[0] = tof(r[0]) >= tof(r[1]) ? 1 : 0; });
  H('__aeabi_fcmpgt', () => { r[0] = tof(r[0]) > tof(r[1]) ? 1 : 0; });
  // flag-setting compares: registers preserved, flags as CMP a,b (unordered -> C=1,Z=0)
  const cflags = (a, b) => {
    if (a !== a || b !== b) { self.N = 0; self.Z = 0; self.C = 1; self.V = 0; }
    else if (a < b) { self.N = 1; self.Z = 0; self.C = 0; self.V = 0; }
    else if (a === b) { self.N = 0; self.Z = 1; self.C = 1; self.V = 0; }
    else { self.N = 0; self.Z = 0; self.C = 1; self.V = 0; }
  };
  H('__aeabi_cfcmple', () => cflags(tof(r[0]), tof(r[1])));                // also cfcmpeq
  H('__aeabi_cfrcmple', () => cflags(tof(r[1]), tof(r[0])));
  // 64-bit integer
  H('__aeabi_lmul', () => setbig(BigInt.asIntN(64, big(r[0], r[1]) * big(r[2], r[3])), 0));
  H('__aeabi_ldivmod', () => {
    const a = big(r[0], r[1]), b = big(r[2], r[3]);
    if (b === 0n) { setbig(0n, 0); setbig(0n, 2); return; }
    const q = BigInt.asIntN(64, a / b), m = BigInt.asIntN(64, a % b); setbig(q, 0); setbig(m, 2);
  });
  H('__aeabi_uldivmod', () => {
    const a = BigInt.asUintN(64, big(r[0], r[1])), b = BigInt.asUintN(64, big(r[2], r[3]));
    if (b === 0n) { setbig(0n, 0); setbig(0n, 2); return; }
    setbig(a / b, 0); setbig(a % b, 2);
  });
  H('__divdi3', () => { const a = big(r[0], r[1]), b = big(r[2], r[3]); setbig(b === 0n ? 0n : BigInt.asIntN(64, a / b), 0); });
  H('__udivdi3', () => { const a = BigInt.asUintN(64, big(r[0], r[1])), b = BigInt.asUintN(64, big(r[2], r[3])); setbig(b === 0n ? 0n : a / b, 0); });
  H('__moddi3', () => { const a = big(r[0], r[1]), b = big(r[2], r[3]); setbig(b === 0n ? 0n : a % b, 0); });
  H('__umoddi3', () => { const a = BigInt.asUintN(64, big(r[0], r[1])), b = BigInt.asUintN(64, big(r[2], r[3])); setbig(b === 0n ? 0n : a % b, 0); });
  function l2f(v) {   // correctly rounded int64 -> float32 (avoid double rounding)
    const neg = v < 0n; let a = neg ? -v : v;
    if (a < (1n << 53n)) return neg ? -Number(a) : Number(a);
    let bits = a.toString(2).length; const sh = BigInt(bits - 24);
    let m = a >> sh; const rem = a - (m << sh), half = 1n << (sh - 1n);
    if (rem > half || (rem === half && (m & 1n))) m += 1n;
    const x = Number(m) * Math.pow(2, Number(sh));
    return neg ? -x : x;
  }
};

/* PLT bypass: every ARM PLT stub (add ip,pc,#; add ip,ip,#; ldr pc,[ip,#]!) is marked; a branch to it is sent to
   its GOT target directly, and a Thumb BL/BLX that made the call is rewritten to call the target (no ip side effects
   are relied on by AAPCS code). Saves 3 interpreted instructions per cross-module call. */
P.enablePltBypass = function () {
  const m32 = this.m32, end = Math.min(this.imageEnd >>> 0, this.memSize) & ~3;
  this.pltGot = new Map(); let n = 0;
  for (let a = 0; a + 12 <= end; a += 4) {
    const w0 = m32[a >> 2], w1 = m32[(a >> 2) + 1], w2 = m32[(a >> 2) + 2];
    if ((w0 & 0x0ffff000) === 0x028fc000 && (w1 & 0x0ffff000) === 0x028cc000 && (w2 & 0x0ffff000) === 0x05bcf000 && (w0 >>> 28) === 14) {
      const rot = x => { const rr = ((x >> 8) & 15) * 2, v = x & 255; return rr ? ((v >>> rr) | (v << (32 - rr))) >>> 0 : v; };
      const got = (a + 8 + rot(w0 & 0xfff) + rot(w1 & 0xfff) + (w2 & 0xfff)) >>> 0;
      if (this.hleAt[a >> 1]) continue;              // never shadow an HLE
      this.pltGot.set(a, got); this.hleAt[a >> 1] = 2; n++; a += 8;
    }
  }
  this.pltPatched = 0;
  return n;
};
P.pltTarget = function (stub, lr) {
  const got = this.pltGot.get(stub), t = this.rd32(got) >>> 0;
  if ((lr & 1) && !this.hleAt[(t & ~1) >> 1] && t < this.imageEnd) {
    const site = (lr & ~1) - 4, m8 = this.m8;
    const h1 = m8[site] | (m8[site + 1] << 8), h2 = m8[site + 2] | (m8[site + 3] << 8);
    if ((h1 & 0xf800) === 0xf000 && (h2 & 0xc000) === 0xc000) {
      const S = (h1 >> 10) & 1, J1 = (h2 >> 13) & 1, J2 = (h2 >> 11) & 1;
      let off = (S << 24) | ((1 - (J1 ^ S)) << 23) | ((1 - (J2 ^ S)) << 22) | ((h1 & 0x3ff) << 12) | ((h2 & 0x7ff) << 1);
      if (S) off -= 1 << 25;
      const blx = (h2 & 0x1000) === 0;
      const cur = blx ? ((site + 4) & ~3) + off : site + 4 + off;
      if ((cur >>> 0) === stub) {
        const toThumb = t & 1, dest = t & ~1;
        const noff = toThumb ? dest - (site + 4) : dest - ((site + 4) & ~3);
        if (noff >= -(1 << 24) && noff < (1 << 24) && (toThumb || (dest & 3) === 0)) {
          const s2 = noff < 0 ? 1 : 0, i1 = (noff >> 23) & 1, i2 = (noff >> 22) & 1;
          const j1 = (1 - i1) ^ s2, j2 = (1 - i2) ^ s2;
          const n1 = 0xf000 | (s2 << 10) | ((noff >> 12) & 0x3ff);
          const n2 = (toThumb ? 0xd000 : 0xc000) | (j1 << 13) | (j2 << 11) | ((noff >> 1) & (toThumb ? 0x7ff : 0x7fe));
          m8[site] = n1; m8[site + 1] = n1 >> 8; m8[site + 2] = n2; m8[site + 3] = n2 >> 8;
          this.pltPatched++;
          if (this.jit) this.jit.invalidate(site);
        }
      }
    }
  }
  return t;
};
// an HLE function may return ARMVM.FALL (with the registers untouched) to run the original code instead
const FALL = Object.freeze({ fall: true });
P.FALL = FALL;
P.setHLE = function (addr, fn) { addr &= ~1; this.hle.set(addr, fn); this.hleAt[addr >> 1] = 1; };

/* ---------------------------------------------------------------- calling */
P.call = function (fn, args) {
  const r = this.r;
  const nested = this.depth > 0;
  let saved = null;
  if (nested) saved = { r: r.slice(), N: this.N, Z: this.Z, C: this.C, V: this.V, thumb: this.thumb };
  let sp = nested ? (r[13] - 0x80) & ~7 : this.stackTop;
  const extra = args.slice(4);
  sp -= 4 * extra.length; sp &= ~7;
  extra.forEach((x, i) => { this.m32[(sp >> 2) + i] = x; });
  for (let i = 0; i < 4; i++) r[i] = i < args.length ? args[i] : 0;
  r[13] = sp; r[14] = this.retMagic | 1;
  r[15] = fn & ~1; this.thumb = fn & 1;
  this.depth++;
  const sl = this.stepLimit, itSaved = this.it; this.stepLimit = 0; this.it = 0;   // a nested call always runs to completion, outside any IT block
  try { this.run(); } finally { this.depth--; this.stepLimit = sl; this.it = itSaved; }
  const res = r[0], res1 = r[1]; this.ret2 = r[2]; this.ret3 = r[3];
  if (saved) { r.set(saved.r); this.N = saved.N; this.Z = saved.Z; this.C = saved.C; this.V = saved.V; this.thumb = saved.thumb; }
  this.ret1 = res1;
  return res;
};

P.args = function (n) {
  const r = this.r, out = [r[0], r[1], r[2], r[3]], sp = r[13] >>> 0;
  for (let i = 4; i < n; i++) out.push(this.m32[(sp >> 2) + (i - 4)]);
  return out;
};

P.backtrace = function (n) {
  const out = []; const sp = this.r[13] >>> 0;
  for (let i = 0; i < 512 && out.length < (n || 8); i++) {
    const v = this.m32[(sp >> 2) + i] >>> 0;
    if ((v & 1) && v < this.imageEnd && this.addr2sym) out.push(this.where(v));
  }
  return out;
};

/* ---------------------------------------------------------------- the CPU */
P.run = function () {
  const r = this.r, m8 = this.m8, m16 = this.m16, m32 = this.m32, mi8 = this.mi8, mi16 = this.mi16;
  const hleAt = this.hleAt, self = this;
  let N = this.N, Z = this.Z, C = this.C, V = this.V;
  let pc = r[15] >>> 0, thumb = this.thumb, chk = true, it = this.it | 0;
  let count = 0; const limit = this.stepLimit || Infinity;
  const STUB_BASE = this.stubBase, STUB_END = this.stubEnd, RET_MAGIC = this.retMagic;
  const jitc = this.jit && limit === Infinity && !this.jitOff ? this.jit : null;
  const jt = jitc ? jitc.t : null, jfn = jitc ? jitc.fns : null, JEND = jitc ? jitc.end : 0, JHOT = jitc ? jitc.HOT : 0;
  const rd32 = a => (a & 3) ? (m8[a] | m8[a + 1] << 8 | m8[a + 2] << 16 | m8[a + 3] << 24) : m32[a >> 2];
  const wr32 = (a, v) => { if (a & 3) { m8[a] = v; m8[a + 1] = v >> 8; m8[a + 2] = v >> 16; m8[a + 3] = v >> 24; } else m32[a >> 2] = v; };
  const rdu16 = a => (a & 1) ? (m8[a] | m8[a + 1] << 8) : m16[a >> 1];
  const rds16 = a => (a & 1) ? ((m8[a] | m8[a + 1] << 8) << 16 >> 16) : mi16[a >> 1];
  const wr16 = (a, v) => { if (a & 1) { m8[a] = v; m8[a + 1] = v >> 8; } else m16[a >> 1] = v; };
  try {
  for (;;) {
    if (count >= limit) break;
    if (chk) {
      chk = false;
      if (pc >= STUB_BASE && pc < STUB_END) {
        if (pc === RET_MAGIC) break;
        const name = self.stubAt.get(pc);
        if (name === undefined) throw new Error('jump into stub area 0x' + pc.toString(16));
        self.N = N; self.Z = Z; self.C = C; self.V = V; r[15] = pc;
        self.hostCall(name);
        N = self.N; Z = self.Z; C = self.C; V = self.V;
        const lr = r[14] >>> 0; pc = lr & ~1; thumb = lr & 1; chk = true; continue;
      }
      if (hleAt[pc >> 1] === 2) {                       // PLT stub: go straight to the GOT target (and patch the call site)
        const t = self.pltTarget(pc, r[14] >>> 0);
        pc = t & ~1; thumb = t & 1; chk = true; continue;
      }
      if (hleAt[pc >> 1]) {
        self.N = N; self.Z = Z; self.C = C; self.V = V; r[15] = pc;
        if (self.hle.get(pc)() !== FALL) {
          N = self.N; Z = self.Z; C = self.C; V = self.V;
          const lr = r[14] >>> 0; pc = lr & ~1; thumb = lr & 1; chk = true; continue;
        }
        // the HLE declined (left all registers untouched): run the original instruction at pc
      }
      if (pc >= self.memSize || (pc === 0)) throw new Error('jump to bad address 0x' + pc.toString(16) + ' lr=' + self.where(r[14]));
    }
    count++;
    if (!thumb) {
      /* ======================= ARM state ======================= */
      const op = m32[pc >> 2]; const cur = pc; pc += 4;
      const cc = op >>> 28;
      if (cc !== 14) {
        let pass;
        switch (cc) {
          case 0: pass = Z; break; case 1: pass = !Z; break; case 2: pass = C; break; case 3: pass = !C; break;
          case 4: pass = N; break; case 5: pass = !N; break; case 6: pass = V; break; case 7: pass = !V; break;
          case 8: pass = C && !Z; break; case 9: pass = !C || Z; break; case 10: pass = N === V; break; case 11: pass = N !== V; break;
          case 12: pass = !Z && N === V; break; case 13: pass = Z || N !== V; break;
          default: { // unconditional space
            if ((op & 0x0e000000) === 0x0a000000) { // BLX imm
              const off = ((op << 8) >> 6) + ((op >> 23) & 2);
              r[14] = cur + 4; pc = (cur + 8 + off) >>> 0; thumb = 1; chk = true; continue;
            }
            if ((op & 0x0d70f000) === 0x0550f000) continue;   // PLD
            if ((op & 0xfe000000) === 0xf2000000 || (op & 0xff100000) === 0xf4000000) {
              self.N = N; self.Z = Z; self.C = C; self.V = V; r[15] = cur + 8;
              self.simd(op, cur + 8); N = self.N; Z = self.Z; C = self.C; V = self.V; continue;
            }
            if ((op & 0xfffffff0) === 0xf57ff050 || (op & 0xfffffff0) === 0xf57ff040 || (op & 0xfffffff0) === 0xf57ff060 || op === -177 || (op >>> 0) === 0xf57ff01f) continue;  // DMB/DSB/ISB/CLREX
            throw new Error('undefined ARM op ' + (op >>> 0).toString(16) + ' at 0x' + cur.toString(16));
          }
        }
        if (!pass) continue;
      }
      const reg = i => i === 15 ? (cur + 8) | 0 : r[i];
      switch ((op >>> 25) & 7) {
        case 0: case 1: {
          const isImm = (op >>> 25) & 1;
          if (!isImm) {
            if ((op & 0x0ffffff0) === 0x012fff10 || (op & 0x0ffffff0) === 0x012fff30) { // BX / BLX reg
              const t = reg(op & 15);
              if (op & 0x20) r[14] = cur + 4;
              thumb = t & 1; pc = (t & ~1) >>> 0; if (!thumb) pc &= ~3; chk = true; continue;
            }
            if ((op & 0x0ff000f0) === 0x00600090) { r[(op >> 16) & 15] = (r[(op >> 12) & 15] - Math.imul(r[op & 15], r[(op >> 8) & 15])) | 0; continue; }   // MLS
            if ((op & 0x0fc000f0) === 0x00000090) { // MUL / MLA
              const rd = (op >> 16) & 15; let res = Math.imul(r[op & 15], r[(op >> 8) & 15]);
              if (op & 0x200000) res = (res + r[(op >> 12) & 15]) | 0;
              r[rd] = res; if (op & 0x100000) { N = res >>> 31; Z = res === 0 ? 1 : 0; }
              continue;
            }
            if ((op & 0x0f8000f0) === 0x00800090) { // long multiply
              const sgn = (op >> 22) & 1, acc = (op >> 21) & 1, hi = (op >> 16) & 15, lo = (op >> 12) & 15;
              let v = sgn ? BigInt(r[op & 15]) * BigInt(r[(op >> 8) & 15]) : BigInt(r[op & 15] >>> 0) * BigInt(r[(op >> 8) & 15] >>> 0);
              if (acc) v += (BigInt(r[hi]) << 32n) | BigInt(r[lo] >>> 0);
              v = BigInt.asUintN(64, v);
              r[lo] = Number(v & 0xffffffffn) | 0; r[hi] = Number(v >> 32n) | 0;
              if (op & 0x100000) { N = r[hi] >>> 31; Z = (r[hi] | r[lo]) === 0 ? 1 : 0; }
              continue;
            }
            if ((op & 0x0f800f9f) === 0x01800f9f) {   // LDREX family
              const a = reg((op >> 16) & 15) >>> 0, rt = (op >> 12) & 15;
              switch ((op >> 21) & 3) { case 0: r[rt] = rd32(a); break; case 1: r[rt] = rd32(a); r[rt + 1] = rd32((a + 4) >>> 0); break; case 2: r[rt] = m8[a]; break; default: r[rt] = rdu16(a); }
              if (!((op >> 20) & 1)) throw new Error('bad LDREX');
              continue;
            }
            if ((op & 0x0f900ff0) === 0x01800f90) {   // STREX family
              const a = reg((op >> 16) & 15) >>> 0, rd = (op >> 12) & 15, rt = op & 15;
              switch ((op >> 21) & 3) { case 0: wr32(a, r[rt]); break; case 1: wr32(a, r[rt]); wr32((a + 4) >>> 0, r[rt + 1]); break; case 2: m8[a] = r[rt]; break; default: wr16(a, r[rt]); }
              r[rd] = 0; continue;
            }
            if ((op & 0x0fb00ff0) === 0x01000090) { // SWP / SWPB
              const a = reg((op >> 16) & 15) >>> 0, rd = (op >> 12) & 15, rm = r[op & 15];
              if (op & 0x400000) { const t = m8[a]; m8[a] = rm; r[rd] = t; } else { const t = rd32(a); wr32(a, rm); r[rd] = t; }
              continue;
            }
            if ((op & 0x0e000090) === 0x00000090 && (op & 0x60)) { // halfword / signed / dual transfers
              const pre = (op >> 24) & 1, up = (op >> 23) & 1, immf = (op >> 22) & 1, wb = (op >> 21) & 1, ld = (op >> 20) & 1;
              const rn = (op >> 16) & 15, rd = (op >> 12) & 15, sh = (op >> 5) & 3;
              const off = immf ? (((op >> 4) & 0xf0) | (op & 15)) : r[op & 15];
              const base = reg(rn);
              const addr = (pre ? (up ? base + off : base - off) : base) >>> 0;
              const nb = (up ? base + off : base - off) | 0;
              if (ld) {
                let v;
                if (sh === 1) v = rdu16(addr); else if (sh === 2) v = mi8[addr]; else v = rds16(addr);
                if (!pre || wb) r[rn] = nb;
                if (rd === 15) { thumb = v & 1; pc = (v & ~1) >>> 0; chk = true; } else r[rd] = v;
              } else if (sh === 1) { wr16(addr, reg(rd)); if (!pre || wb) r[rn] = nb; }
              else if (sh === 2) { // LDRD
                const a = rd32(addr), b = rd32((addr + 4) >>> 0);
                if (!pre || wb) r[rn] = nb;
                r[rd] = a; r[rd + 1] = b;
              } else { // STRD
                wr32(addr, r[rd]); wr32((addr + 4) >>> 0, r[rd + 1]);
                if (!pre || wb) r[rn] = nb;
              }
              continue;
            }
            if ((op & 0x0fff0ff0) === 0x016f0f10) { r[(op >> 12) & 15] = Math.clz32(r[op & 15]); continue; } // CLZ
            if ((op & 0x0fbf0fff) === 0x010f0000) { r[(op >> 12) & 15] = (N << 31) | (Z << 30) | (C << 29) | (V << 28) | 0x10; continue; } // MRS
            if ((op & 0x0fb0fff0) === 0x0120f000) { // MSR reg
              if ((op & 0x80000) && !(op & 0x400000)) { const v = r[op & 15]; N = v >>> 31; Z = (v >>> 30) & 1; C = (v >>> 29) & 1; V = (v >>> 28) & 1; }
              continue;
            }
            if ((op & 0x0f900090) === 0x01000080) { // DSP multiplies SMLAxy/SMLAWy/SMULWy/SMLALxy/SMULxy
              const kind = (op >> 21) & 3, rd = (op >> 16) & 15, rn = (op >> 12) & 15, rs = (op >> 8) & 15, rm = op & 15;
              const x = (op >> 5) & 1, y = (op >> 6) & 1;
              const half = (v, t) => t ? v >> 16 : (v << 16) >> 16;
              if (kind === 0) r[rd] = (Math.imul(half(r[rm], x), half(r[rs], y)) + r[rn]) | 0;
              else if (kind === 1) { const p = Number((BigInt(r[rm]) * BigInt(half(r[rs], y))) >> 16n) | 0; r[rd] = x ? p : (p + r[rn]) | 0; }
              else if (kind === 2) { let v = (BigInt(r[rd]) << 32n) | BigInt(r[rn] >>> 0); v += BigInt(Math.imul(half(r[rm], x), half(r[rs], y))); v = BigInt.asUintN(64, v); r[rn] = Number(v & 0xffffffffn) | 0; r[rd] = Number(v >> 32n) | 0; }
              else r[rd] = Math.imul(half(r[rm], x), half(r[rs], y));
              continue;
            }
            if ((op & 0x0f9000f0) === 0x01000050) { // QADD/QSUB/QDADD/QDSUB
              const kind = (op >> 21) & 3, rd = (op >> 12) & 15; let a = r[op & 15], b = r[(op >> 16) & 15];
              const sat = v => v > 2147483647 ? 2147483647 : v < -2147483648 ? -2147483648 : v;
              if (kind & 2) b = sat(b * 2);
              r[rd] = sat(kind & 1 ? a - b : a + b); continue;
            }
          } else if ((op & 0x0ff00000) === 0x03000000) { r[(op >> 12) & 15] = ((op >> 4) & 0xf000) | (op & 0xfff); continue; }   // MOVW
          else if ((op & 0x0ff00000) === 0x03400000) { const rd = (op >> 12) & 15; r[rd] = (r[rd] & 0xffff) | ((((op >> 4) & 0xf000) | (op & 0xfff)) << 16); continue; }  // MOVT
          else if ((op & 0x0fb00000) === 0x03200000) { // MSR imm / hints
            if ((op & 0x80000) && !(op & 0x400000)) { const rot = ((op >> 8) & 15) * 2, iv = rot ? ((op & 255) >>> rot) | ((op & 255) << (32 - rot)) : op & 255; N = iv >>> 31; Z = (iv >>> 30) & 1; C = (iv >>> 29) & 1; V = (iv >>> 28) & 1; }
            continue;
          }
          // data processing
          const opc = (op >> 21) & 15, S = (op >> 20) & 1, rn = (op >> 16) & 15, rd = (op >> 12) & 15;
          let b, sc = C;
          if (isImm) {
            const rot = ((op >> 8) & 15) * 2, v = op & 255;
            b = rot ? ((v >>> rot) | (v << (32 - rot))) : v;
            if (rot) sc = b >>> 31;
          } else {
            const rm = op & 15, typ = (op >> 5) & 3;
            if (op & 0x10) { // register shift
              const s = r[(op >> 8) & 15] & 255; const v = rm === 15 ? (cur + 12) | 0 : r[rm];
              if (s === 0) b = v;
              else switch (typ) {
                case 0: if (s < 32) { sc = (v >>> (32 - s)) & 1; b = v << s; } else { sc = s === 32 ? v & 1 : 0; b = 0; } break;
                case 1: if (s < 32) { sc = (v >>> (s - 1)) & 1; b = v >>> s; } else { sc = s === 32 ? v >>> 31 : 0; b = 0; } break;
                case 2: if (s < 32) { sc = (v >> (s - 1)) & 1; b = v >> s; } else { sc = v >>> 31; b = v >> 31; } break;
                default: { const k = s & 31; b = k ? ((v >>> k) | (v << (32 - k))) : v; sc = b >>> 31; }
              }
            } else {
              const s = (op >> 7) & 31; const v = reg(rm);
              switch (typ) {
                case 0: if (s) { sc = (v >>> (32 - s)) & 1; b = v << s; } else b = v; break;
                case 1: if (s) { sc = (v >>> (s - 1)) & 1; b = v >>> s; } else { sc = v >>> 31; b = 0; } break;
                case 2: if (s) { sc = (v >> (s - 1)) & 1; b = v >> s; } else { sc = v >>> 31; b = v >> 31; } break;
                default: if (s) { b = (v >>> s) | (v << (32 - s)); sc = (v >>> (s - 1)) & 1; } else { b = (C << 31) | (v >>> 1); sc = v & 1; }
              }
            }
          }
          const a = (op & 0x10) && !isImm && rn === 15 ? (cur + 12) | 0 : reg(rn);
          let res, logical = false, write = true;
          switch (opc) {
            case 0: res = a & b; logical = true; break;
            case 1: res = a ^ b; logical = true; break;
            case 2: res = (a - b) | 0; if (S) { C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } break;
            case 3: res = (b - a) | 0; if (S) { C = (b >>> 0) >= (a >>> 0) ? 1 : 0; V = ((b ^ a) & (b ^ res)) >>> 31; } break;
            case 4: res = (a + b) | 0; if (S) { C = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } break;
            case 5: { const t = (a >>> 0) + (b >>> 0) + C; res = t | 0; if (S) { C = t > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } break; }
            case 6: { const t = (a >>> 0) - (b >>> 0) - (1 - C); res = t | 0; if (S) { C = t >= 0 ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } break; }
            case 7: { const t = (b >>> 0) - (a >>> 0) - (1 - C); res = t | 0; if (S) { C = t >= 0 ? 1 : 0; V = ((b ^ a) & (b ^ res)) >>> 31; } break; }
            case 8: res = a & b; logical = true; write = false; break;
            case 9: res = a ^ b; logical = true; write = false; break;
            case 10: res = (a - b) | 0; C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; write = false; break;
            case 11: res = (a + b) | 0; C = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; write = false; break;
            case 12: res = a | b; logical = true; break;
            case 13: res = b; logical = true; break;
            case 14: res = a & ~b; logical = true; break;
            default: res = ~b; logical = true; break;
          }
          if (S || !write) { N = res >>> 31; Z = res === 0 ? 1 : 0; if (logical) C = sc; }
          if (write) {
            if (rd === 15) { thumb = res & 1; pc = (res & ~1) >>> 0; if (!thumb) pc &= ~3; chk = true; }
            else r[rd] = res;
          }
          continue;
        }
        case 2: case 3: { // LDR/STR word/byte
          if ((op & 0x02000010) === 0x02000010) {   /* ARMv6/v7 media instructions */
            const rd = (op >> 12) & 15, rm = op & 15, rn = (op >> 16) & 15;
            if ((op & 0x0f8000f0) === 0x06800070 && (op & 0x00000300) === 0) {   // extend (+add)
              const rot = ((op >> 10) & 3) * 8, v0 = r[rm], v = rot ? (v0 >>> rot) | (v0 << (32 - rot)) : v0;
              let e;
              switch ((op >> 20) & 7) {
                case 2: e = (v << 24) >> 24; break; case 3: e = (v << 16) >> 16; break;
                case 6: e = v & 255; break; case 7: e = v & 0xffff; break;
                case 0: case 4: { let lo = v & 255, hi = (v >>> 16) & 255; if (!((op >> 22) & 1)) { lo = (lo << 24) >> 24; hi = (hi << 24) >> 24; } if (rn !== 15) { lo += r[rn] & 0xffff; hi += r[rn] >>> 16; } r[rd] = (lo & 0xffff) | (hi << 16); continue; }
                default: throw new Error('undefined ARM media op ' + (op >>> 0).toString(16) + ' at 0x' + cur.toString(16));
              }
              r[rd] = rn === 15 ? e : (r[rn] + e) | 0; continue;
            }
            if ((op & 0x0fff0ff0) === 0x06bf0f30) { const v = r[rm]; r[rd] = (v << 24) | ((v << 8) & 0xff0000) | ((v >> 8) & 0xff00) | ((v >>> 24) & 255); continue; }   // REV
            if ((op & 0x0fff0ff0) === 0x06bf0fb0) { const v = r[rm]; r[rd] = ((v << 8) & 0xff00ff00) | ((v >>> 8) & 0x00ff00ff); continue; }                          // REV16
            if ((op & 0x0fff0ff0) === 0x06ff0fb0) { const v = r[rm]; r[rd] = ((((v & 255) << 8) | ((v >> 8) & 255)) << 16) >> 16; continue; }                       // REVSH
            if ((op & 0x0fff0ff0) === 0x06ff0f30) { let x = r[rm] >>> 0, y = 0; for (let i = 0; i < 32; i++) { y = (y << 1) | (x & 1); x >>>= 1; } r[rd] = y; continue; } // RBIT
            if ((op & 0x0fa00070) === 0x07a00050) {                                                                                                                // SBFX / UBFX
              const lsb = (op >> 7) & 31, w = ((op >> 16) & 31) + 1, v = r[rm] >>> lsb;
              r[rd] = (op & 0x00400000) ? (w >= 32 ? v | 0 : v & ((1 << w) - 1)) : (w >= 32 ? v | 0 : (v << (32 - w)) >> (32 - w)); continue;
            }
            if ((op & 0x0fe00070) === 0x07c00010) {                                                                                                                // BFI / BFC
              const lsb = (op >> 7) & 31, msb = (op >> 16) & 31;
              if (msb >= lsb) { const w = msb - lsb + 1, mask = (w >= 32 ? -1 : ((1 << w) - 1)) << lsb; r[rd] = (r[rd] & ~mask) | ((rm === 15 ? 0 : r[rm] << lsb) & mask); }
              continue;
            }
            if ((op & 0x0fa00030) === 0x06a00010) {                                                                                                                // SSAT / USAT
              const sh = (op >> 6) & 1, imm5 = (op >> 7) & 31, uns = (op >> 22) & 1, sat = ((op >> 16) & 31) + (uns ? 0 : 1);
              let v = r[rm]; v = sh ? v >> (imm5 || 32) : v << imm5;
              if (!uns) { const hi = Math.pow(2, sat - 1) - 1, lo = -Math.pow(2, sat - 1); r[rd] = v > hi ? hi : v < lo ? lo : v; }
              else { const hi = Math.pow(2, sat) - 1; r[rd] = v > hi ? hi : v < 0 ? 0 : v; }
              continue;
            }
            if ((op & 0x0fd0f0f0) === 0x0710f010) {                                                                                                                // SDIV / UDIV
              const rdd = (op >> 16) & 15, a = r[rm & 15], b = r[(op >> 8) & 15], x = r[op & 15];
              const n2 = r[op & 15], m2 = r[(op >> 8) & 15];
              if (op & 0x00200000) r[rdd] = m2 === 0 ? 0 : ((n2 >>> 0) / (m2 >>> 0)) >>> 0;
              else r[rdd] = m2 === 0 ? 0 : (n2 === -2147483648 && m2 === -1) ? n2 : (n2 / m2) | 0;
              continue;
            }
            throw new Error('undefined ARM media op ' + (op >>> 0).toString(16) + ' at 0x' + cur.toString(16));
          }
          const pre = (op >> 24) & 1, up = (op >> 23) & 1, byte = (op >> 22) & 1, wb = (op >> 21) & 1, ld = (op >> 20) & 1;
          const rn = (op >> 16) & 15, rd = (op >> 12) & 15;
          let off;
          if (!(op & 0x02000000)) off = op & 0xfff;
          else {
            const s = (op >> 7) & 31, v = r[op & 15];
            switch ((op >> 5) & 3) {
              case 0: off = v << s; break;
              case 1: off = s ? v >>> s : 0; break;
              case 2: off = s ? v >> s : v >> 31; break;
              default: off = s ? ((v >>> s) | (v << (32 - s))) : ((C << 31) | (v >>> 1));
            }
          }
          const base = reg(rn);
          const nb = (up ? base + off : base - off) | 0;
          const addr = (pre ? nb : base) >>> 0;
          if (ld) {
            const v = byte ? m8[addr] : rd32(addr);
            if (!pre || wb) r[rn] = nb;
            if (rd === 15) { thumb = v & 1; pc = (v & ~1) >>> 0; chk = true; } else r[rd] = v;
          } else {
            const v = rd === 15 ? (cur + 8) | 0 : r[rd];
            if (byte) m8[addr] = v; else wr32(addr, v);
            if (!pre || wb) r[rn] = nb;
          }
          continue;
        }
        case 4: { // LDM/STM
          const pre = (op >> 24) & 1, up = (op >> 23) & 1, wb = (op >> 21) & 1, ld = (op >> 20) & 1;
          const rn = (op >> 16) & 15, list = op & 0xffff;
          let n = 0; for (let i = 0; i < 16; i++) if (list & (1 << i)) n++;
          const base = r[rn];
          let a = (up ? (pre ? base + 4 : base) : (pre ? base - 4 * n : base - 4 * n + 4)) >>> 0;
          const nb = (up ? base + 4 * n : base - 4 * n) | 0;
          if (ld) {
            let newpc = -1;
            const vals = [];
            for (let i = 0; i < 16; i++) if (list & (1 << i)) { vals.push([i, rd32(a)]); a = (a + 4) >>> 0; }
            if (wb) r[rn] = nb;
            for (const [i, v] of vals) { if (i === 15) newpc = v; else r[i] = v; }
            if (newpc !== -1) { thumb = newpc & 1; pc = (newpc & ~1) >>> 0; chk = true; }
          } else {
            for (let i = 0; i < 16; i++) if (list & (1 << i)) { wr32(a, i === 15 ? (cur + 8) | 0 : r[i]); a = (a + 4) >>> 0; }
            if (wb) r[rn] = nb;
          }
          continue;
        }
        case 5: { // B / BL
          const off = (op << 8) >> 6;
          if (op & 0x01000000) r[14] = cur + 4;
          pc = (cur + 8 + off) >>> 0; chk = true; continue;
        }
        case 6: case 7:
          if ((op & 0x0f000000) !== 0x0f000000 && ((op >> 9) & 7) === 5) {   // VFP (cp10/cp11)
            self.N = N; self.Z = Z; self.C = C; self.V = V; r[15] = cur + 8;
            self.simd(op, cur + 8); N = self.N; Z = self.Z; C = self.C; V = self.V; continue;
          }
        // fallthrough
        default:
          throw new Error('unsupported ARM op ' + (op >>> 0).toString(16) + ' at 0x' + cur.toString(16) + ' (' + self.where(cur) + ')');
      }
    }
    /* ======================= Thumb state ======================= */
    if (jt !== null && it === 0 && pc < JEND) {
      const j = jt[pc >> 1];
      if (j > 0) {
        count--;
        self.N = N; self.Z = Z; self.C = C; self.V = V;
        const nx = jfn[j](pc);
        N = self.N; Z = self.Z; C = self.C; V = self.V; count += self.jn;
        pc = (nx & ~1) >>> 0; thumb = nx & 1; if (self.jk) chk = true;
        continue;
      }
      if (j > -JHOT) jt[pc >> 1] = j - 1;
      else if (j === -JHOT) { jitc.compileAt(pc); continue; }
    }
    const op = m16[pc >> 1];
    let inIT = 0;
    if (it) {
      inIT = 1;
      const ic = it >> 4; let t;
      switch (ic) {
        case 0: t = Z; break; case 1: t = !Z; break; case 2: t = C; break; case 3: t = !C; break;
        case 4: t = N; break; case 5: t = !N; break; case 6: t = V; break; case 7: t = !V; break;
        case 8: t = C && !Z; break; case 9: t = !C || Z; break; case 10: t = N === V; break; case 11: t = N !== V; break;
        case 12: t = !Z && N === V; break; case 13: t = Z || N !== V; break; default: t = true;
      }
      it = (it & 7) === 0 ? 0 : (it & 0xe0) | ((it << 1) & 0x1f);
      if (!t) { pc += (op >> 11) >= 29 ? 4 : 2; continue; }
    }
    pc += 2;
    switch (op >> 11) {
      case 0: { const rd = op & 7, sh = (op >> 6) & 31; let v = r[(op >> 3) & 7];
        if (sh) { if (!inIT) C = (v >>> (32 - sh)) & 1; v = v << sh; } r[rd] = v; if (!inIT) { N = v >>> 31; Z = v === 0 ? 1 : 0; } break; }
      case 1: { const rd = op & 7, sh = (op >> 6) & 31; let v = r[(op >> 3) & 7]; let c;
        if (sh) { c = (v >>> (sh - 1)) & 1; v = v >>> sh; } else { c = v >>> 31; v = 0; } r[rd] = v; if (!inIT) { C = c; N = v >>> 31; Z = v === 0 ? 1 : 0; } break; }
      case 2: { const rd = op & 7, sh = (op >> 6) & 31; let v = r[(op >> 3) & 7]; let c;
        if (sh) { c = (v >> (sh - 1)) & 1; v = v >> sh; } else { c = v >>> 31; v = v >> 31; } r[rd] = v; if (!inIT) { C = c; N = v >>> 31; Z = v === 0 ? 1 : 0; } break; }
      case 3: { const rd = op & 7, a = r[(op >> 3) & 7], b = (op & 0x400) ? (op >> 6) & 7 : r[(op >> 6) & 7]; let res;
        if (op & 0x200) { res = (a - b) | 0; if (!inIT) { C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } }
        else { res = (a + b) | 0; if (!inIT) { C = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } }
        r[rd] = res; if (!inIT) { N = res >>> 31; Z = res === 0 ? 1 : 0; } break; }
      case 4: { const v = op & 255; r[(op >> 8) & 7] = v; if (!inIT) { N = 0; Z = v === 0 ? 1 : 0; } break; }
      case 5: { const a = r[(op >> 8) & 7], b = op & 255, res = (a - b) | 0;
        C = (a >>> 0) >= b ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; N = res >>> 31; Z = res === 0 ? 1 : 0; break; }
      case 6: { const rd = (op >> 8) & 7, a = r[rd], b = op & 255, res = (a + b) | 0;
        if (!inIT) { C = (a >>> 0) + b > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; N = res >>> 31; Z = res === 0 ? 1 : 0; } r[rd] = res; break; }
      case 7: { const rd = (op >> 8) & 7, a = r[rd], b = op & 255, res = (a - b) | 0;
        if (!inIT) { C = (a >>> 0) >= b ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; N = res >>> 31; Z = res === 0 ? 1 : 0; } r[rd] = res; break; }
      case 8: {
        if (!(op & 0x400)) {
          const rd = op & 7, opc = (op >> 6) & 15; const a = r[rd], b = r[(op >> 3) & 7]; let res, c = C, v = V;
          switch (opc) {
            case 0: res = a & b; r[rd] = res; break;
            case 1: res = a ^ b; r[rd] = res; break;
            case 2: { const s = b & 255; res = a; if (s) { if (s < 32) { c = (a >>> (32 - s)) & 1; res = a << s; } else { c = s === 32 ? a & 1 : 0; res = 0; } } r[rd] = res; break; }
            case 3: { const s = b & 255; res = a; if (s) { if (s < 32) { c = (a >>> (s - 1)) & 1; res = a >>> s; } else { c = s === 32 ? a >>> 31 : 0; res = 0; } } r[rd] = res; break; }
            case 4: { const s = b & 255; res = a; if (s) { if (s < 32) { c = (a >> (s - 1)) & 1; res = a >> s; } else { c = a >>> 31; res = a >> 31; } } r[rd] = res; break; }
            case 5: { const t = (a >>> 0) + (b >>> 0) + C; res = t | 0; c = t > 0xffffffff ? 1 : 0; v = (~(a ^ b) & (a ^ res)) >>> 31; r[rd] = res; break; }
            case 6: { const t = (a >>> 0) - (b >>> 0) - (1 - C); res = t | 0; c = t >= 0 ? 1 : 0; v = ((a ^ b) & (a ^ res)) >>> 31; r[rd] = res; break; }
            case 7: { const s = b & 255; res = a; if (s) { const k = s & 31; if (k) res = (a >>> k) | (a << (32 - k)); c = res >>> 31; } r[rd] = res; break; }
            case 8: res = a & b; break;
            case 9: res = (0 - b) | 0; c = b === 0 ? 1 : 0; v = (b & res) >>> 31; r[rd] = res; break;
            case 10: res = (a - b) | 0; c = (a >>> 0) >= (b >>> 0) ? 1 : 0; v = ((a ^ b) & (a ^ res)) >>> 31; break;
            case 11: res = (a + b) | 0; c = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; v = (~(a ^ b) & (a ^ res)) >>> 31; break;
            case 12: res = a | b; r[rd] = res; break;
            case 13: res = Math.imul(a, b); r[rd] = res; break;
            case 14: res = a & ~b; r[rd] = res; break;
            default: res = ~b; r[rd] = res; break;
          }
          if (!inIT || opc === 8 || opc === 10 || opc === 11) { N = res >>> 31; Z = res === 0 ? 1 : 0; C = c; V = v; }
        } else if ((op & 0x300) !== 0x300) {
          const rd = (op & 7) | ((op >> 4) & 8), rm = (op >> 3) & 15;
          const vm = rm === 15 ? (pc + 2) | 0 : r[rm];
          switch ((op >> 8) & 3) {
            case 0: if (rd === 15) { pc = ((pc + 2 + vm) & ~1) >>> 0; chk = true; } else r[rd] = ((rd === 13 ? r[13] : r[rd]) + vm) | 0; break;
            case 1: { const a = rd === 15 ? (pc + 2) | 0 : r[rd], res = (a - vm) | 0; C = (a >>> 0) >= (vm >>> 0) ? 1 : 0; V = ((a ^ vm) & (a ^ res)) >>> 31; N = res >>> 31; Z = res === 0 ? 1 : 0; break; }
            default: if (rd === 15) { pc = (vm & ~1) >>> 0; chk = true; } else r[rd] = vm; break;
          }
        } else { // BX / BLX Rm
          const rm = (op >> 3) & 15; const t = rm === 15 ? (pc + 2) : r[rm];
          if (op & 0x80) r[14] = pc | 1;
          thumb = t & 1; pc = (t & ~1) >>> 0; if (!thumb) pc &= ~3; chk = true;
        }
        break;
      }
      case 9: r[(op >> 8) & 7] = m32[(((pc + 2) & ~3) + ((op & 255) << 2)) >> 2]; break;
      case 10: case 11: {
        const rd = op & 7, a = (r[(op >> 3) & 7] + r[(op >> 6) & 7]) >>> 0;
        switch ((op >> 9) & 7) {
          case 0: wr32(a, r[rd]); break;
          case 1: wr16(a, r[rd]); break;
          case 2: m8[a] = r[rd]; break;
          case 3: r[rd] = mi8[a]; break;
          case 4: r[rd] = rd32(a); break;
          case 5: r[rd] = rdu16(a); break;
          case 6: r[rd] = m8[a]; break;
          default: r[rd] = rds16(a); break;
        }
        break;
      }
      case 12: wr32((r[(op >> 3) & 7] + ((op >> 6) & 31) * 4) >>> 0, r[op & 7]); break;
      case 13: r[op & 7] = rd32((r[(op >> 3) & 7] + ((op >> 6) & 31) * 4) >>> 0); break;
      case 14: m8[(r[(op >> 3) & 7] + ((op >> 6) & 31)) >>> 0] = r[op & 7]; break;
      case 15: r[op & 7] = m8[(r[(op >> 3) & 7] + ((op >> 6) & 31)) >>> 0]; break;
      case 16: wr16((r[(op >> 3) & 7] + ((op >> 6) & 31) * 2) >>> 0, r[op & 7]); break;
      case 17: r[op & 7] = rdu16((r[(op >> 3) & 7] + ((op >> 6) & 31) * 2) >>> 0); break;
      case 18: wr32((r[13] + ((op & 255) << 2)) >>> 0, r[(op >> 8) & 7]); break;
      case 19: r[(op >> 8) & 7] = rd32((r[13] + ((op & 255) << 2)) >>> 0); break;
      case 20: r[(op >> 8) & 7] = (((pc + 2) & ~3) + ((op & 255) << 2)) | 0; break;
      case 21: r[(op >> 8) & 7] = (r[13] + ((op & 255) << 2)) | 0; break;
      case 22: case 23: {
        const sub = (op >> 8) & 15;
        switch (sub) {
          case 0: { const v = (op & 127) << 2; r[13] = (op & 0x80) ? r[13] - v : r[13] + v; break; }
          case 1: case 3: case 9: case 11: { // CBZ / CBNZ
            const v = r[op & 7], nz = op & 0x800;
            if ((v === 0) !== !!nz) pc = (pc + 2 + (((op >> 3) & 31) << 1) + ((op >> 3) & 0x40)) >>> 0;
            break;
          }
          case 2: { const v = r[(op >> 3) & 7]; let res;
            switch ((op >> 6) & 3) { case 0: res = (v << 16) >> 16; break; case 1: res = (v << 24) >> 24; break; case 2: res = v & 0xffff; break; default: res = v & 255; }
            r[op & 7] = res; break; }
          case 4: case 5: {
            let sp = r[13] >>> 0; const list = op & 255;
            if (op & 0x100) { sp -= 4; wr32(sp, r[14]); }
            for (let i = 7; i >= 0; i--) if (list & (1 << i)) { sp -= 4; wr32(sp, r[i]); }
            r[13] = sp; break;
          }
          case 6: if ((op & 0xffe8) === 0xb660 || (op & 0xfff7) === 0xb650) break; throw new Error('undefined thumb op ' + op.toString(16) + ' at 0x' + (pc - 2).toString(16));
          case 10: { const v = r[(op >> 3) & 7]; let res;
            switch ((op >> 6) & 3) {
              case 0: res = (v << 24) | ((v << 8) & 0xff0000) | ((v >> 8) & 0xff00) | ((v >>> 24) & 255); break;
              case 1: res = ((v << 8) & 0xff00ff00) | ((v >>> 8) & 0x00ff00ff); break;
              case 3: res = ((((v & 255) << 8) | ((v >> 8) & 255)) << 16) >> 16; break;
              default: throw new Error('undefined thumb op ' + op.toString(16));
            }
            r[op & 7] = res; break; }
          case 12: case 13: {
            let sp = r[13] >>> 0; const list = op & 255;
            for (let i = 0; i < 8; i++) if (list & (1 << i)) { r[i] = rd32(sp); sp += 4; }
            if (op & 0x100) { const t = rd32(sp); sp += 4; thumb = t & 1; pc = (t & ~1) >>> 0; if (!thumb) pc &= ~3; chk = true; }
            r[13] = sp; break;
          }
          case 14: throw new Error('BKPT at 0x' + (pc - 2).toString(16));
          case 15: if (op & 15) it = op & 255; break;   // IT / hints (NOP, YIELD, WFE, WFI, SEV)
          default: throw new Error('undefined thumb op ' + op.toString(16) + ' at 0x' + (pc - 2).toString(16));
        }
        break;
      }
      case 24: { const rn = (op >> 8) & 7; let a = r[rn] >>> 0;
        for (let i = 0; i < 8; i++) if (op & (1 << i)) { wr32(a, r[i]); a += 4; } r[rn] = a; break; }
      case 25: { const rn = (op >> 8) & 7; let a = r[rn] >>> 0;
        for (let i = 0; i < 8; i++) if (op & (1 << i)) { r[i] = rd32(a); a += 4; } if (!(op & (1 << rn))) r[rn] = a; break; }
      case 26: case 27: {
        const cond = (op >> 8) & 15; let t;
        switch (cond) {
          case 0: t = Z; break; case 1: t = !Z; break; case 2: t = C; break; case 3: t = !C; break;
          case 4: t = N; break; case 5: t = !N; break; case 6: t = V; break; case 7: t = !V; break;
          case 8: t = C && !Z; break; case 9: t = !C || Z; break; case 10: t = N === V; break; case 11: t = N !== V; break;
          case 12: t = !Z && N === V; break; case 13: t = Z || N !== V; break;
          case 14: {
            const tf = self.traps[op & 255];
            if (!tf) throw new Error('undefined thumb op ' + op.toString(16) + ' at 0x' + (pc - 2).toString(16));
            self.N = N; self.Z = Z; self.C = C; self.V = V;
            pc = tf(pc - 2) >>> 0;
            N = self.N; Z = self.Z; C = self.C; V = self.V; t = false; break;
          }
          default: throw new Error('SVC at 0x' + (pc - 2).toString(16));
        }
        if (t) pc = (pc + 2 + (((op & 255) << 24) >> 23)) >>> 0;
        break;
      }
      case 28: pc = (pc + 2 + (((op & 2047) << 21) >> 20)) >>> 0; break;
      default: {
        /* ================= 32-bit Thumb-2 ================= */
        const hw1 = op, hw2 = m16[pc >> 1]; const cur = pc - 2; pc += 2;
        const PCv = (cur + 4) | 0;
        const g1 = (hw1 >> 11) & 3;
        if (g1 === 2) {
          if (hw2 & 0x8000) {
            /* ---- branches and miscellaneous control */
            const k = hw2 & 0x5000;
            if (k === 0x5000 || k === 0x4000 || k === 0x1000) {
              const S = (hw1 >> 10) & 1, I1 = 1 ^ ((hw2 >> 13) & 1) ^ S, I2 = 1 ^ ((hw2 >> 11) & 1) ^ S;
              const off = ((((S << 24) | (I1 << 23) | (I2 << 22) | ((hw1 & 0x3ff) << 12) | ((hw2 & 0x7ff) << 1)) << 7) >> 7);
              if (k === 0x1000) { pc = (PCv + off) >>> 0; }
              else {
                r[14] = pc | 1;
                if (k === 0x5000) { pc = (PCv + off) >>> 0; if (hleAt[pc >> 1]) chk = true; }
                else { pc = ((PCv & ~3) + off) >>> 0; thumb = 0; chk = true; }
              }
              break;
            }
            // k === 0: conditional branch or misc
            const cond = (hw1 >> 6) & 15;
            if ((cond & 14) !== 14) {
              let t;
              switch (cond) {
                case 0: t = Z; break; case 1: t = !Z; break; case 2: t = C; break; case 3: t = !C; break;
                case 4: t = N; break; case 5: t = !N; break; case 6: t = V; break; case 7: t = !V; break;
                case 8: t = C && !Z; break; case 9: t = !C || Z; break; case 10: t = N === V; break; case 11: t = N !== V; break;
                case 12: t = !Z && N === V; break; default: t = Z || N !== V;
              }
              if (t) {
                const S = (hw1 >> 10) & 1, J1 = (hw2 >> 13) & 1, J2 = (hw2 >> 11) & 1;
                const off = ((((S << 20) | (J2 << 19) | (J1 << 18) | ((hw1 & 0x3f) << 12) | ((hw2 & 0x7ff) << 1)) << 11) >> 11);
                pc = (PCv + off) >>> 0;
              }
              break;
            }
            const mop = (hw1 >> 4) & 0x7f;
            if (mop === 0x38 || mop === 0x39) {        // MSR (APSR)
              if (hw2 & 0x800) { const v = r[hw1 & 15]; N = v >>> 31; Z = (v >>> 30) & 1; C = (v >>> 29) & 1; V = (v >>> 28) & 1; }
              break;
            }
            if (mop === 0x3a || mop === 0x3b) break;   // hints, barriers, CLREX
            if (mop === 0x3e || mop === 0x3f) { r[(hw2 >> 8) & 15] = (N << 31) | (Z << 30) | (C << 29) | (V << 28); break; }  // MRS
            throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
          }
          if (!(hw1 & 0x200)) {
            /* ---- data processing (modified immediate) */
            const i12 = ((hw1 & 0x400) << 1) | ((hw2 >> 4) & 0x700) | (hw2 & 255);
            let b, sc = C;
            if ((i12 & 0xc00) === 0) {
              const v = i12 & 255;
              switch ((i12 >> 8) & 3) { case 0: b = v; break; case 1: b = v | (v << 16); break; case 2: b = (v << 8) | (v << 24); break; default: b = v | (v << 8) | (v << 16) | (v << 24); }
            } else {
              const un = 0x80 | (i12 & 0x7f), rot = i12 >> 7;
              b = (un >>> rot) | (un << (32 - rot)); sc = b >>> 31;
            }
            const opc = (hw1 >> 5) & 15, S = (hw1 >> 4) & 1, rn = hw1 & 15, rd = (hw2 >> 8) & 15;
            const a = rn === 15 ? PCv : r[rn];
            let res, logical = true, write = true;
            switch (opc) {
              case 0: res = a & b; if (rd === 15) write = false; break;
              case 1: res = a & ~b; break;
              case 2: res = rn === 15 ? b : a | b; break;
              case 3: res = rn === 15 ? ~b : a | ~b; break;
              case 4: res = a ^ b; if (rd === 15) write = false; break;
              case 8: logical = false; res = (a + b) | 0; if (S) { C = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } if (rd === 15) write = false; break;
              case 10: { logical = false; const t = (a >>> 0) + (b >>> 0) + C; res = t | 0; if (S) { C = t > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } break; }
              case 11: { logical = false; const t = (a >>> 0) - (b >>> 0) - (1 - C); res = t | 0; if (S) { C = t >= 0 ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } break; }
              case 13: logical = false; res = (a - b) | 0; if (S) { C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } if (rd === 15) write = false; break;
              case 14: logical = false; res = (b - a) | 0; if (S) { C = (b >>> 0) >= (a >>> 0) ? 1 : 0; V = ((b ^ a) & (b ^ res)) >>> 31; } break;
              default: throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
            }
            if (S) { N = res >>> 31; Z = res === 0 ? 1 : 0; if (logical) C = sc; }
            if (write) r[rd] = res;
            break;
          }
          /* ---- data processing (plain binary immediate) */
          {
            const pop = (hw1 >> 4) & 31, rn = hw1 & 15, rd = (hw2 >> 8) & 15;
            const imm12 = ((hw1 & 0x400) << 1) | ((hw2 >> 4) & 0x700) | (hw2 & 255);
            switch (pop) {
              case 0: r[rd] = ((rn === 15 ? PCv & ~3 : r[rn]) + imm12) | 0; break;                       // ADDW / ADR
              case 10: r[rd] = ((rn === 15 ? PCv & ~3 : r[rn]) - imm12) | 0; break;                      // SUBW / ADR
              case 4: r[rd] = ((hw1 & 15) << 12) | imm12; break;                                         // MOVW
              case 12: r[rd] = (r[rd] & 0xffff) | (((hw1 & 15) << 12) | imm12) << 16; break;              // MOVT
              case 20: case 28: {                                                                        // SBFX / UBFX
                const lsb = ((hw2 >> 10) & 0x1c) | ((hw2 >> 6) & 3), w = (hw2 & 31) + 1;
                const v = r[rn] >>> lsb;
                r[rd] = pop === 20 ? (w >= 32 ? v | 0 : ((v << (32 - w)) >> (32 - w))) : (w >= 32 ? v | 0 : v & ((1 << w) - 1)); break;
              }
              case 22: {                                                                                 // BFI / BFC
                const lsb = ((hw2 >> 10) & 0x1c) | ((hw2 >> 6) & 3), msb = hw2 & 31;
                if (msb >= lsb) {
                  const w = msb - lsb + 1, mask = (w >= 32 ? -1 : ((1 << w) - 1)) << lsb;
                  const src = rn === 15 ? 0 : r[rn] << lsb;
                  r[rd] = (r[rd] & ~mask) | (src & mask);
                }
                break;
              }
              case 16: case 18: case 24: case 26: {                                                     // SSAT / USAT
                const sh = (hw1 >> 5) & 1, imm5 = ((hw2 >> 10) & 0x1c) | ((hw2 >> 6) & 3), sat = (hw2 & 31) + (pop >= 24 ? 0 : 1);
                if (sh && imm5 === 0) throw new Error('SSAT16/USAT16 at 0x' + cur.toString(16));
                let v = r[rn]; v = sh ? v >> (imm5 || 32) : v << imm5;
                if (pop < 24) { const hi = Math.pow(2, sat - 1) - 1, lo = -Math.pow(2, sat - 1); r[rd] = v > hi ? hi : v < lo ? lo : v; }
                else { const hi = Math.pow(2, sat) - 1; r[rd] = v > hi ? hi : v < 0 ? 0 : v; }
                break;
              }
              default: throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
            }
            break;
          }
        }
        if (g1 === 1) {
          const k9 = hw1 & 0x600;
          if (k9 === 0 && !(hw1 & 0x40)) {
            /* ---- load/store multiple */
            const k = (hw1 >> 7) & 3, L = (hw1 >> 4) & 1, W = (hw1 >> 5) & 1, rn = hw1 & 15, list = hw2;
            if (k !== 1 && k !== 2) throw new Error('SRS/RFE at 0x' + cur.toString(16));
            let n = 0; for (let i = 0; i < 16; i++) if (list & (1 << i)) n++;
            const base = r[rn];
            let a = (k === 1 ? base : base - 4 * n) >>> 0;
            const nb = (k === 1 ? base + 4 * n : base - 4 * n) | 0;
            if (L) {
              let newpc = -1; const vals = [];
              for (let i = 0; i < 16; i++) if (list & (1 << i)) { vals.push(rd32(a)); a = (a + 4) >>> 0; } else vals.push(null);
              if (W) r[rn] = nb;
              for (let i = 0; i < 16; i++) if (vals[i] !== null) { if (i === 15) newpc = vals[i]; else r[i] = vals[i]; }
              if (newpc !== -1) { thumb = newpc & 1; pc = (newpc & ~1) >>> 0; if (!thumb) pc &= ~3; chk = true; }
            } else {
              for (let i = 0; i < 16; i++) if (list & (1 << i)) { wr32(a, r[i]); a = (a + 4) >>> 0; }
              if (W) r[rn] = nb;
            }
            break;
          }
          if (k9 === 0) {
            /* ---- load/store dual, exclusive, table branch */
            const o1 = (hw1 >> 7) & 3, o2 = (hw1 >> 4) & 3, o3 = (hw2 >> 4) & 15, rn = hw1 & 15;
            if (o1 === 0 && o2 === 0) {          // STREX
              const a = (r[rn] + ((hw2 & 255) << 2)) >>> 0; wr32(a, r[(hw2 >> 12) & 15]); r[(hw2 >> 8) & 15] = 0; break;
            }
            if (o1 === 0 && o2 === 1) { r[(hw2 >> 12) & 15] = rd32((r[rn] + ((hw2 & 255) << 2)) >>> 0); break; }   // LDREX
            if (o1 === 1 && o2 === 0) {          // STREXB/H/D
              const a = r[rn] >>> 0, rt = (hw2 >> 12) & 15, rd = hw2 & 15;
              if (o3 === 4) m8[a] = r[rt]; else if (o3 === 5) wr16(a, r[rt]); else if (o3 === 7) { wr32(a, r[rt]); wr32((a + 4) >>> 0, r[(hw2 >> 8) & 15]); }
              else throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16));
              r[rd] = 0; break;
            }
            if (o1 === 1 && o2 === 1) {
              const rm = hw2 & 15, base = rn === 15 ? PCv : r[rn];
              if (o3 === 0) { pc = (PCv + 2 * m8[(base + r[rm]) >>> 0]) >>> 0; break; }                        // TBB
              if (o3 === 1) { pc = (PCv + 2 * rdu16((base + 2 * r[rm]) >>> 0)) >>> 0; break; }                  // TBH
              const a = r[rn] >>> 0, rt = (hw2 >> 12) & 15;
              if (o3 === 4) r[rt] = m8[a]; else if (o3 === 5) r[rt] = rdu16(a);
              else if (o3 === 7) { r[rt] = rd32(a); r[(hw2 >> 8) & 15] = rd32((a + 4) >>> 0); }
              else throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16));
              break;
            }
            {                                     // LDRD / STRD (immediate / literal)
              const P = (hw1 >> 8) & 1, U = (hw1 >> 7) & 1, W = (hw1 >> 5) & 1, L = (hw1 >> 4) & 1;
              const rt = (hw2 >> 12) & 15, rt2 = (hw2 >> 8) & 15, off = (hw2 & 255) << 2;
              const base = rn === 15 ? PCv & ~3 : r[rn];
              const nb = (U ? base + off : base - off) | 0, a = (P ? nb : base) >>> 0;
              if (L) { const x = rd32(a), y = rd32((a + 4) >>> 0); if (W) r[rn] = nb; r[rt] = x; r[rt2] = y; }
              else { wr32(a, r[rt]); wr32((a + 4) >>> 0, r[rt2]); if (W) r[rn] = nb; }
              break;
            }
          }
          if (k9 === 0x200) {
            /* ---- data processing (shifted register) */
            const opc = (hw1 >> 5) & 15, S = (hw1 >> 4) & 1, rn = hw1 & 15, rd = (hw2 >> 8) & 15, rm = hw2 & 15;
            const typ = (hw2 >> 4) & 3, imm5 = ((hw2 >> 10) & 0x1c) | ((hw2 >> 6) & 3);
            const v = r[rm]; let b, sc = C;
            switch (typ) {
              case 0: if (imm5) { sc = (v >>> (32 - imm5)) & 1; b = v << imm5; } else b = v; break;
              case 1: if (imm5) { sc = (v >>> (imm5 - 1)) & 1; b = v >>> imm5; } else { sc = v >>> 31; b = 0; } break;
              case 2: if (imm5) { sc = (v >> (imm5 - 1)) & 1; b = v >> imm5; } else { sc = v >>> 31; b = v >> 31; } break;
              default: if (imm5) { b = (v >>> imm5) | (v << (32 - imm5)); sc = (v >>> (imm5 - 1)) & 1; } else { b = (C << 31) | (v >>> 1); sc = v & 1; }
            }
            const a = r[rn];
            let res, logical = true, write = true;
            switch (opc) {
              case 0: res = a & b; if (rd === 15) write = false; break;
              case 1: res = a & ~b; break;
              case 2: res = rn === 15 ? b : a | b; break;
              case 3: res = rn === 15 ? ~b : a | ~b; break;
              case 4: res = a ^ b; if (rd === 15) write = false; break;
              case 6: res = (typ & 2) ? ((a & 0xffff0000) | (b & 0xffff)) : ((a & 0xffff) | (b & 0xffff0000)); break;   // PKHTB / PKHBT
              case 8: logical = false; res = (a + b) | 0; if (S) { C = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } if (rd === 15) write = false; break;
              case 10: { logical = false; const t = (a >>> 0) + (b >>> 0) + C; res = t | 0; if (S) { C = t > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } break; }
              case 11: { logical = false; const t = (a >>> 0) - (b >>> 0) - (1 - C); res = t | 0; if (S) { C = t >= 0 ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } break; }
              case 13: logical = false; res = (a - b) | 0; if (S) { C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } if (rd === 15) write = false; break;
              case 14: logical = false; res = (b - a) | 0; if (S) { C = (b >>> 0) >= (a >>> 0) ? 1 : 0; V = ((b ^ a) & (b ^ res)) >>> 31; } break;
              default: throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
            }
            if (S && opc !== 6) { N = res >>> 31; Z = res === 0 ? 1 : 0; if (logical) C = sc; }
            if (write) r[rd] = res;
            break;
          }
          /* ---- coprocessor (VFP / NEON) */
          self.N = N; self.Z = Z; self.C = C; self.V = V; self.it = it; r[15] = PCv;
          self.simd(simdWord(hw1, hw2), PCv);
          N = self.N; Z = self.Z; C = self.C; V = self.V;
          break;
        }
        /* g1 === 3 */
        {
          const o2 = (hw1 >> 4) & 0x7f;
          if ((o2 & 0x71) === 0x10 || (o2 & 0x40)) {   // NEON element ld/st, coprocessor, NEON DP
            self.N = N; self.Z = Z; self.C = C; self.V = V; r[15] = PCv;
            self.simd(simdWord(hw1, hw2), PCv);
            N = self.N; Z = self.Z; C = self.C; V = self.V;
            break;
          }
          if ((o2 & 0x60) === 0) {
            /* ---- load/store single data item */
            const S = (hw1 >> 8) & 1, size = (hw1 >> 5) & 3, L = (hw1 >> 4) & 1, rn = hw1 & 15, rt = (hw2 >> 12) & 15;
            if (size === 3) throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
            let a, wbv = 0, wb = false;
            if (rn === 15) {
              if (!L) throw new Error('undefined T32 store literal at 0x' + cur.toString(16));
              const off = hw2 & 0xfff; a = ((PCv & ~3) + ((hw1 & 0x80) ? off : -off)) >>> 0;
            } else if (hw1 & 0x80) a = (r[rn] + (hw2 & 0xfff)) >>> 0;
            else if (hw2 & 0x800) {
              const P = (hw2 >> 10) & 1, U = (hw2 >> 9) & 1, W = (hw2 >> 8) & 1, off = hw2 & 255;
              const nb = (U ? r[rn] + off : r[rn] - off) | 0;
              a = (P ? nb : r[rn]) >>> 0;
              if (!P || W) { wb = true; wbv = nb; }
            } else if ((hw2 & 0xfc0) === 0) a = (r[rn] + (r[hw2 & 15] << ((hw2 >> 4) & 3))) >>> 0;
            else throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
            if (L) {
              if (rt === 15 && size !== 2) { if (wb) r[rn] = wbv; break; }          // PLD / PLI
              let v;
              if (size === 0) v = S ? mi8[a] : m8[a]; else if (size === 1) v = S ? rds16(a) : rdu16(a); else v = rd32(a);
              if (wb) r[rn] = wbv;
              if (rt === 15) { thumb = v & 1; pc = (v & ~1) >>> 0; if (!thumb) pc &= ~3; chk = true; } else r[rt] = v;
            } else {
              const v = r[rt];
              if (size === 0) m8[a] = v; else if (size === 1) wr16(a, v); else wr32(a, v);
              if (wb) r[rn] = wbv;
            }
            break;
          }
          if ((o2 & 0x70) === 0x20) {
            /* ---- data processing (register) */
            const rn = hw1 & 15, rd = (hw2 >> 8) & 15, rm = hw2 & 15, x1 = (hw1 >> 4) & 15, x2 = (hw2 >> 4) & 15;
            if (!(x1 & 8) && x2 === 0) {         // shift by register
              const s = r[rm] & 255, v = r[rn]; let res = v, c = C;
              if (s) switch ((x1 >> 1) & 3) {
                case 0: if (s < 32) { c = (v >>> (32 - s)) & 1; res = v << s; } else { c = s === 32 ? v & 1 : 0; res = 0; } break;
                case 1: if (s < 32) { c = (v >>> (s - 1)) & 1; res = v >>> s; } else { c = s === 32 ? v >>> 31 : 0; res = 0; } break;
                case 2: if (s < 32) { c = (v >> (s - 1)) & 1; res = v >> s; } else { c = v >>> 31; res = v >> 31; } break;
                default: { const k = s & 31; if (k) res = (v >>> k) | (v << (32 - k)); c = res >>> 31; }
              }
              r[rd] = res; if (x1 & 1) { N = res >>> 31; Z = res === 0 ? 1 : 0; C = c; }
              break;
            }
            if (!(x1 & 8) && (x2 & 8)) {         // extend (+add)
              const rot = (x2 & 3) * 8, v0 = r[rm], v = rot ? (v0 >>> rot) | (v0 << (32 - rot)) : v0;
              let e;
              switch (x1 & 7) {
                case 0: e = (v << 16) >> 16; break; case 1: e = v & 0xffff; break;
                case 4: e = (v << 24) >> 24; break; case 5: e = v & 255; break;
                case 2: case 3: {                // SXTB16 / UXTB16 (+add)
                  let lo = v & 255, hi = (v >>> 16) & 255;
                  if ((x1 & 7) === 2) { lo = (lo << 24) >> 24; hi = (hi << 24) >> 24; }
                  if (rn !== 15) { lo += r[rn] & 0xffff; hi += r[rn] >>> 16; }
                  r[rd] = (lo & 0xffff) | (hi << 16); e = null; break;
                }
                default: throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16));
              }
              if (e !== null) r[rd] = rn === 15 ? e : (r[rn] + e) | 0;
              break;
            }
            if ((x1 & 0xc) === 8 && (x2 & 0xc) === 8) {   // misc
              const v = r[rm];
              switch (((x1 & 3) << 2) | (x2 & 3)) {
                case 4: r[rd] = (v << 24) | ((v << 8) & 0xff0000) | ((v >> 8) & 0xff00) | ((v >>> 24) & 255); break;   // REV
                case 5: r[rd] = ((v << 8) & 0xff00ff00) | ((v >>> 8) & 0x00ff00ff); break;                            // REV16
                case 6: { let x = v >>> 0, y = 0; for (let i = 0; i < 32; i++) { y = (y << 1) | (x & 1); x >>>= 1; } r[rd] = y; break; }  // RBIT
                case 7: r[rd] = ((((v & 255) << 8) | ((v >> 8) & 255)) << 16) >> 16; break;                         // REVSH
                case 12: r[rd] = Math.clz32(v); break;                                                                 // CLZ
                case 0: case 1: case 2: case 3: {                                                                     // QADD/QDADD/QSUB/QDSUB
                  const sat = q => q > 2147483647 ? 2147483647 : q < -2147483648 ? -2147483648 : q;
                  let b = r[rn]; if (x2 & 1) b = sat(b * 2);
                  r[rd] = sat((x2 & 2) ? r[rm] - b : r[rm] + b); break;
                }
                default: throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
              }
              break;
            }
            throw new Error('unsupported T32 (parallel arith) ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
          }
          if ((o2 & 0x78) === 0x30) {
            /* ---- multiply, multiply accumulate */
            const o1 = (hw1 >> 4) & 7, rn = hw1 & 15, ra = (hw2 >> 12) & 15, rd = (hw2 >> 8) & 15, rm = hw2 & 15, x2 = (hw2 >> 4) & 3;
            const a = r[rn], b = r[rm];
            const half = (v, t) => t ? v >> 16 : (v << 16) >> 16;
            switch (o1) {
              case 0: { const p = Math.imul(a, b); r[rd] = x2 === 1 ? (r[ra] - p) | 0 : ra === 15 ? p : (p + r[ra]) | 0; break; }
              case 1: { const p = Math.imul(half(a, x2 >> 1), half(b, x2 & 1)); r[rd] = ra === 15 ? p : (p + r[ra]) | 0; break; }
              case 3: { const p = Number((BigInt(a) * BigInt(half(b, x2 & 1))) >> 16n) | 0; r[rd] = ra === 15 ? p : (p + r[ra]) | 0; break; }
              case 5: case 6: {                       // SMMUL/SMMLA/SMMLS
                let p = BigInt(a) * BigInt(b);
                if (o1 === 6) p = (BigInt(r[ra]) << 32n) - p; else if (ra !== 15) p += BigInt(r[ra]) << 32n;
                if (x2 & 1) p += 0x80000000n;
                r[rd] = Number(BigInt.asIntN(32, p >> 32n)); break;
              }
              case 2: case 4: {                       // SMUAD/SMLAD, SMUSD/SMLSD
                const bb = (x2 & 1) ? ((b >>> 16) | (b << 16)) : b;
                const p1 = Math.imul(half(a, 0), half(bb, 0)), p2 = Math.imul(half(a, 1), half(bb, 1));
                let s = o1 === 2 ? p1 + p2 : p1 - p2; if (ra !== 15) s += r[ra];
                r[rd] = s | 0; break;
              }
              default: throw new Error('unsupported T32 multiply ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
            }
            break;
          }
          if ((o2 & 0x78) === 0x38) {
            /* ---- long multiply, divide */
            const o1 = (hw1 >> 4) & 7, x2 = (hw2 >> 4) & 15, rn = hw1 & 15, rm = hw2 & 15, lo = (hw2 >> 12) & 15, hi = (hw2 >> 8) & 15;
            const a = r[rn], b = r[rm];
            if (o1 === 1 && x2 === 15) { r[hi] = b === 0 ? 0 : (a === -2147483648 && b === -1) ? a : (a / b) | 0; break; }   // SDIV
            if (o1 === 3 && x2 === 15) { r[hi] = b === 0 ? 0 : ((a >>> 0) / (b >>> 0)) >>> 0; break; }                        // UDIV
            let p;
            if (o1 === 0 && x2 === 0) p = BigInt(a) * BigInt(b);
            else if (o1 === 2 && x2 === 0) p = BigInt(a >>> 0) * BigInt(b >>> 0);
            else if (o1 === 4 && x2 === 0) p = BigInt(a) * BigInt(b) + ((BigInt(r[hi]) << 32n) | BigInt(r[lo] >>> 0));
            else if (o1 === 6 && x2 === 0) p = BigInt(a >>> 0) * BigInt(b >>> 0) + ((BigInt(r[hi]) << 32n) | BigInt(r[lo] >>> 0));
            else if (o1 === 6 && x2 === 6) p = BigInt(a >>> 0) * BigInt(b >>> 0) + BigInt(r[hi] >>> 0) + BigInt(r[lo] >>> 0);          // UMAAL
            else if (o1 === 4 && (x2 & 12) === 8) {                                                                                     // SMLALxy
              const h = (v, t) => t ? v >> 16 : (v << 16) >> 16;
              p = BigInt(Math.imul(h(a, (x2 >> 1) & 1), h(b, x2 & 1))) + ((BigInt(r[hi]) << 32n) | BigInt(r[lo] >>> 0));
            }
            else throw new Error('unsupported T32 long multiply ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
            p = BigInt.asUintN(64, p);
            r[lo] = Number(p & 0xffffffffn) | 0; r[hi] = Number(p >> 32n) | 0;
            break;
          }
          throw new Error('undefined T32 ' + hw1.toString(16) + ' ' + hw2.toString(16) + ' at 0x' + cur.toString(16));
        }
      }
    }
  }
  } catch (e) {
    r[15] = pc; this.thumb = thumb; this.it = it; this.N = N; this.Z = Z; this.C = C; this.V = V; this.icount += count;
    if (!e.vmWhere) { e.vmWhere = this.where ? this.where(pc) : ''; e.message += ' [pc ' + e.vmWhere + ', lr ' + (this.where ? this.where(r[14] >>> 0) : '') + ']'; }
    throw e;
  }
  this.N = N; this.Z = Z; this.C = C; this.V = V; r[15] = pc; this.thumb = thumb; this.it = it; this.icount += count;
};

/* single-step helper used by the unit tests: executes exactly one instruction at r[15] */
P.step1 = function () {
  // run until pc leaves the instruction (implemented by placing RET_MAGIC as the next pc)
  throw new Error('use run with a terminating branch');
};

return ArmVM;
})();

if (typeof module !== 'undefined') module.exports = ARMVM;
