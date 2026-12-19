/* Host for SEED2 (ch.seedtwo.market 1.0.9, libndk_seed_two.so, ARMv5 Thumb).
   Emulates bionic libc, JNI and the Java side (Ndk*Manager classes), and captures the GLES1 frame.
   Online parts of the app (OpenFeint, SponsorPay, banner, memory-hack list, billing) are not implemented at all:
   there is no code path here that opens a connection. */
'use strict';

const SeedGame = (() => {
const ArmVM = (typeof ARMVM !== 'undefined') ? ARMVM : require('./armvm.js');
const GW = 800, GH = 480;
const te = new TextEncoder();
const utf8 = s => te.encode(s);
const latin1 = b => { let s = ''; for (let i = 0; i < b.length; i += 8192) s += String.fromCharCode.apply(null, b.subarray(i, i + 8192)); return s; };
let tdUtf8 = null, tdKr = null, tdU16 = null;
const decUtf8 = b => (tdUtf8 || (tdUtf8 = new TextDecoder('utf-8'))).decode(b);
const decKr = b => { try { return (tdKr || (tdKr = new TextDecoder('euc-kr'))).decode(b); } catch (e) { return latin1(b); } };
const decU16 = b => (tdU16 || (tdU16 = new TextDecoder('utf-16le'))).decode(b);
const f32 = new Float32Array(1), u32 = new Uint32Array(f32.buffer);
const fbits = x => { f32[0] = x; return u32[0] | 0; };
const bitsf = x => { u32[0] = x; return f32[0]; };
const f64 = new Float64Array(1), u32d = new Uint32Array(f64.buffer);

/* JNI signature -> param kinds */
function jsig(sig) {
  const p = sig.slice(1, sig.indexOf(')')); const out = [];
  for (let i = 0; i < p.length; i++) {
    const c = p[i];
    if (c === 'L') { i = p.indexOf(';', i); out.push('L'); }
    else if (c === '[') { while (p[i] === '[') i++; if (p[i] === 'L') i = p.indexOf(';', i); out.push('['); }
    else out.push(c);
  }
  return { params: out, ret: sig.slice(sig.indexOf(')') + 1) };
}

const _cvt = new ArrayBuffer(8), _cu32 = new Uint32Array(_cvt), _cf64 = new Float64Array(_cvt), _cf32 = new Float32Array(_cvt), _ci32 = new Int32Array(_cvt);
function d2fbits(lo, hi) { _cu32[0] = lo; _cu32[1] = hi; const d = _cf64[0]; _cf32[0] = d; return _ci32[0]; }
const BGM = Array.from({ length: 30 }, (_, i) => 'Bg_' + i);
const EFF = [...Array.from({ length: 12 }, (_, i) => 'GpS_' + i), ...Array.from({ length: 9 }, (_, i) => 'HS0_' + i),
  ...Array.from({ length: 7 }, (_, i) => 'HS1_' + i), ...Array.from({ length: 7 }, (_, i) => 'HS2_' + i)];
const MAX_POINT = 99999;                       // the game's own cap (AddSeedPoint)

function SeedGame(opts) {
  this.opts = opts;
  const vm = this.vm = new ArmVM({ memSize: opts.memSize || (64 << 20) });
  vm.hostCall = name => this.hostCall(name);
  vm.loadElf(opts.so);
  // this library imports the libgcc helpers: reuse the engine's JS versions under their import names
  this.math = {}; const M = this.math, real = { sym: vm.sym, set: vm.setHLE }, ids = {};
  vm.sym = new Proxy({}, { get: (_, n) => { ids[n] = n; return n; } });
  vm.setHLE = (n, f) => { M[n] = f; };
  vm.installLibgccHLE();
  vm.sym = real.sym; vm.setHLE = real.set;
  M.__aeabi_idiv = M.__divsi3; M.__aeabi_uidiv = M.__udivsi3;
  {
    const r = vm.r, d = (lo, hi) => { u32d[0] = lo; u32d[1] = hi; return f64[0]; };
    M.__aeabi_dmul = () => { f64[0] = d(r[0], r[1]) * d(r[2], r[3]); r[0] = u32d[0]; r[1] = u32d[1]; };
    M.__aeabi_d2uiz = () => { const x = d(r[0], r[1]); r[0] = !(x > 0) ? 0 : x >= 4294967295 ? -1 : Math.trunc(x) | 0; };
  }
  this.heapBase = (vm.imageEnd + 0xffff) & ~0xffff;
  this.brk = this.heapBase; this.heapEnd = vm.stackTop - 0x200000;
  // Fix: the enemy HP bar. Its slot in the frame is 115 px and the length is worked out for 115 px, but the bar
  // picture is only 85 px, so a full-HP enemy showed a short bar that did not move until about a quarter of the HP
  // was gone. The bar's draw call (monster_uiDraw, both languages) now goes through barDraw, which first draws the
  // picture 30 px further right and then at its place: together they fill the 115 px slot, and the game's clip still
  // cuts them to the HP left. The unused key-event function of the library holds barDraw.
  {
    const at = 0x54de2, host = vm.sym.Java_ch_seed_two_ndk_NdkInputManager_callNativeHandleCletKeyEvent & ~1, draw = vm.sym.CH_DrawBmpImage;
    const bl = (a, t) => { const o = t - (a + 4); return [0xF000 | ((o >> 12) & 0x7ff), 0xF800 | ((o >> 1) & 0x7ff)]; };
    const [h0, l0] = bl(at, draw & ~1);
    if (vm.m16[at >> 1] === h0 && vm.m16[(at >> 1) + 1] === l0) {
      const [h1, l1] = bl(at, host); vm.m16[at >> 1] = h1; vm.m16[(at >> 1) + 1] = l1;
      vm.setHLE(host, () => {
        const a = vm.args(7);
        vm.call(draw, [a[0], a[1], a[2], (a[3] + 30) | 0, a[4], a[5], a[6]]);
        vm.call(draw, a);
      });
    }
  }
  vm.setHLE(vm.sym.RemoveSeedPoint, () => {});   // paid items cost nothing
  // the whole screen is one 512x256 RGB565 buffer (400x240 used, top row first); hand it over instead of going through GL
  vm.setHLE(vm.sym.drawScreenTex, () => { this.screen = vm.r[0] >>> 0; this.drawn = true; });
  const JNI_BASE = vm.extraBase;
  this.freeLists = new Map(); this.big = []; this.locals = []; this.pinned = new Set(); this.natDepth = 0;
  this.objs = new Map(); this.nobj = 0x1000;
  this.methods = []; this.mids = new Map();
  this.env = JNI_BASE; this.jvm = JNI_BASE + 0x10;
  const ftab = JNI_BASE + 0x100, vtab = JNI_BASE + 0x800;
  for (let i = 0; i < 240; i++) vm.m32[(ftab >> 2) + i] = vm.stub('JNI_' + i);
  vm.m32[this.env >> 2] = ftab;
  for (let i = 0; i < 8; i++) vm.m32[(vtab >> 2) + i] = vm.stub('VM_' + i);
  vm.m32[this.jvm >> 2] = vtab;
  this.cls = this.newObj({ t: 'Class', name: 'ch/seed/two' });
  this.activity = this.newObj({ t: 'Activity', cls: 'ch/seed/two/SeedTwoActivity' });
  this.store = opts.saves || {};                // the app's "data" table: name -> Uint8Array
  // assets: name -> {id, path, size}; ids count from 1 in directory order like NdkResourceManager.init
  this.assets = opts.assets; this.res = new Map(); this.resById = [null];
  for (const path of Object.keys(opts.assets).sort()) {
    const m = /^([^/]+)\/([^/]+)$/.exec(path); if (!m) continue;
    const o = { id: this.resById.length, path, size: opts.assets[path].length }; this.res.set(m[2], o); this.resById.push(o);
  }
  this.files = new Map(); this.volume = 10; this.sleepTime = 5; this.input = null;
  this.rnd = opts.seed ? BigInt(opts.seed) : BigInt(Math.floor(Math.random() * 2 ** 40));
  this.tex = new Map(); this.curTex = 0; this.draws = []; this.clear = [0, 0, 0, 1];
  this.trace = opts.trace || null;
}
const P = SeedGame.prototype;
/* ---------------------------------------------------------------- memory */
/* Heap: exact-size free lists for small blocks; address-ordered best-fit list with splitting and
   coalescing for large ones (asset buffers come in many different sizes, and exact-size lists alone
   let the heap grow until "out of memory" in long sessions). Block = 16-byte header (payload size) + payload. */
const BIG = 4096;
P.malloc = function (n) {
  n = ((n >>> 0) + 15) & ~15 || 16;
  if (n <= BIG) {
    const l = this.freeLists.get(n);
    if (l && l.length) return l.pop();
  } else {
    const a = this.bigFit(n);
    if (a) return a;
  }
  const a = this.brk;
  if (a + n + 16 > this.heapEnd) return this.mallocLast(n);
  this.brk += n + 16;
  this.vm.m32[a >> 2] = n; return a + 16;
};
P.bigFit = function (n) {                       // best fit among free large blocks
  const big = this.big || (this.big = []);
  let bi = -1, bn = 0;
  for (let i = 0; i < big.length; i++) { const b = big[i]; if (b.n >= n && (bi < 0 || b.n < bn)) { bi = i; bn = b.n; if (bn === n) break; } }
  if (bi < 0) return 0;
  const b = big[bi];
  if (b.n - n >= BIG + 16) {                    // split: the rest stays free
    const rest = { a: b.a + 16 + n, n: b.n - n - 16 };
    this.vm.m32[rest.a >> 2] = rest.n;
    big[bi] = rest;
  } else { big.splice(bi, 1); n = b.n; }
  this.vm.m32[b.a >> 2] = n; this.bigBytes = (this.bigBytes || 0) - (n + 16);
  return b.a + 16;
};
P.mallocLast = function (n) {                   // heap full: any free block that is large enough
  for (const [sz, l] of this.freeLists) if (sz >= n && l.length) return l.pop();
  const big = this.big || [];
  for (let i = 0; i < big.length; i++) if (big[i].n >= n) { const b = big.splice(i, 1)[0]; this.vm.m32[b.a >> 2] = b.n; return b.a + 16; }
  throw new Error('out of memory (' + (this.brk >> 20) + ' MB)');
};
P.msize = function (a) { return this.vm.m32[(a - 16) >> 2]; };
P.free = function (a) {
  a >>>= 0; if (!a) return;
  if (a < this.heapBase || a >= this.brk) { if (this.opts.log) this.opts.log('bad free 0x' + a.toString(16) + ' ' + this.vm.backtrace(3).join(' < ')); return; }
  const n = this.msize(a);
  if (n <= BIG) { let l = this.freeLists.get(n); if (!l) this.freeLists.set(n, l = []); l.push(a); return; }
  const big = this.big || (this.big = []);
  let blk = { a: a - 16, n };
  // address-ordered insert with coalescing of free neighbours
  let lo = 0, hi = big.length;
  while (lo < hi) { const mid = (lo + hi) >> 1; if (big[mid].a < blk.a) lo = mid + 1; else hi = mid; }
  if (lo < big.length && blk.a + 16 + blk.n === big[lo].a) { blk.n += 16 + big[lo].n; big.splice(lo, 1); }
  if (lo > 0 && big[lo - 1].a + 16 + big[lo - 1].n === blk.a) { lo--; big[lo].n += 16 + blk.n; blk = big[lo]; big.splice(lo, 1); }
  if (blk.a + 16 + blk.n === this.brk) { this.brk = blk.a; return; }     // top of the heap: give it back
  this.vm.m32[blk.a >> 2] = blk.n;
  big.splice(lo, 0, blk);
};
/* JNI local references: arrays and strings handed to native code live until the native call returns
   (or DeleteLocalRef), unless made global. Arrays hold heap memory, so they are freed then. */
P.pin = function (h) { if (h) this.pinned.add(h); return h; };
P.release = function (h) {
  if (!h || this.pinned.has(h)) return;
  const o = this.objs.get(h); if (!o) return;
  if (o.t === 'array') { this.free(o.addr); this.objs.delete(h); }
  else if (o.t === 'String') this.objs.delete(h);
};
P.releaseLocals = function () {
  const l = this.locals; if (!l.length) return;
  for (let i = 0; i < l.length; i++) this.release(l[i]);
  l.length = 0;
};
P.newObj = function (o) { const h = ++this.nobj; this.objs.set(h, o); if (o.t === 'array' || o.t === 'String') this.locals.push(h); return h; };
P.newArray = function (kind, data, len) {
  const sz = { Z: 1, B: 1, C: 2, S: 2, I: 4, J: 8, F: 4, D: 8 }[kind];
  const n = len !== undefined ? len : data.length / sz;
  const a = this.malloc(n * sz || 4);
  if (data) this.vm.m8.set(data, a); else this.vm.m8.fill(0, a, a + n * sz);
  return this.newObj({ t: 'array', kind, addr: a, len: n, esz: sz });
};
P.newString = function (s) { return this.newObj({ t: 'String', s: String(s) }); };
P.str = function (h) { const o = this.objs.get(h); return o && o.t === 'String' ? o.s : ''; };
P.arrBytes = function (h) { const o = this.objs.get(h); return o ? this.vm.m8.slice(o.addr, o.addr + o.len * o.esz) : new Uint8Array(0); };

/* ---------------------------------------------------------------- host call dispatch */
P.hostCall = function (name) {
  const mf = this.math[name]; if (mf) return mf();
  const c0 = name.charCodeAt(0);
  if (c0 === 74 && name.startsWith('JNI_')) return this.jni(+name.slice(4));
  if (c0 === 86 && name.startsWith('VM_')) return this.jvmCall(+name.slice(3));
  if (c0 === 103 && name.charCodeAt(1) === 108) return this.gl(name);
  return this.libc(name);
};

P.jvmCall = function (i) {
  const vm = this.vm, a = vm.args(3);
  if (i === 4 || i === 6) { vm.m32[a[1] >> 2] = this.env; vm.r[0] = 0; return; }   // AttachCurrentThread / GetEnv
  vm.r[0] = 0;
};

/* ---------------------------------------------------------------- GLES 1 (recorded; the page replays it) */
P.gl = function (n) {
  const vm = this.vm, a = vm.args(9);
  if (this.glTrace) this.glTrace(n, a);
  switch (n) {
    case 'glGenTextures': for (let i = 0; i < a[0]; i++) vm.m32[(a[1] >> 2) + i] = this.ntex = (this.ntex || 0) + 1; break;
    case 'glBindTexture': this.curTex = a[1]; break;
    case 'glTexImage2D': this.texUp(true, 0, 0, a[3], a[4], a[6], a[7], a[8] >>> 0); break;
    case 'glTexSubImage2D': this.texUp(false, a[2], a[3], a[4], a[5], a[6], a[7], a[8] >>> 0); break;
    case 'glVertexPointer': this.vptr = [a[0], a[1], a[2], a[3] >>> 0]; break;
    case 'glTexCoordPointer': this.tptr = [a[0], a[1], a[2], a[3] >>> 0]; break;
    case 'glDrawArrays': this.drawList(a[0], Array.from({ length: a[2] }, (_, i) => a[1] + i)); break;
    case 'glDrawElements': this.drawList(a[0], Array.from({ length: a[1] }, (_, i) => a[2] === 0x1401 ? vm.m8[(a[3] >>> 0) + i] : vm.rd16((a[3] >>> 0) + 2 * i))); break;
    default: break;
  }
  vm.r[0] = 0;
};
P.texUp = function (full, x, y, w, h, fmt, type, ptr) {
  this.frame = { full, tex: this.curTex, x, y, w, h, fmt, type, ptr };
  if (this.onTex) this.onTex(this.frame);
};
P.drawList = function (mode, idx) {
  const vm = this.vm, get = (p, i) => {
    const [n, type, stride, ptr] = p, sz = type === 0x1402 ? 2 : 4, o = ptr + i * (stride || n * sz), out = [];
    for (let k = 0; k < n; k++) { const v = type === 0x1402 ? vm.rd16(o + 2 * k) << 16 >> 16 : type === 0x140c ? vm.rd32(o + 4 * k) / 65536 : bitsf(vm.rd32(o + 4 * k)); out.push(v); }
    return out;
  };
  this.draws.push({ mode, tex: this.curTex, v: idx.map(i => get(this.vptr, i)), t: idx.map(i => get(this.tptr, i)) });
};
/* ---------------------------------------------------------------- libc */
P.libcBase = function (n) {
  const vm = this.vm, r = vm.r, m8 = vm.m8, m32 = vm.m32;
  const a = vm.args(4);
  let ret = 0;
  switch (n) {
    case 'malloc': ret = this.malloc(a[0]); break;
    case 'calloc': { const k = Math.imul(a[0], a[1]) >>> 0; ret = this.malloc(k); m8.fill(0, ret, ret + k); break; }
    case 'realloc': {
      const p = a[0] >>> 0, k = a[1] >>> 0;
      if (!p) { ret = this.malloc(k); break; }
      if (!k) { this.free(p); ret = 0; break; }
      const old = this.msize(p);
      if (k <= old) { ret = p; break; }
      ret = this.malloc(k); m8.copyWithin(ret, p, p + old); this.free(p); break;
    }
    case 'free': this.free(a[0]); break;
    case 'memcpy': case 'memmove': if (a[2]) m8.copyWithin(a[0] >>> 0, a[1] >>> 0, (a[1] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case 'memset': if (a[2]) m8.fill(a[1] & 255, a[0] >>> 0, (a[0] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case '__aeabi_memcpy': case '__aeabi_memcpy4': case '__aeabi_memcpy8': case '__aeabi_memmove': case '__aeabi_memmove4': case '__memcpy_chk': case '__memmove_chk':
      if (a[2]) m8.copyWithin(a[0] >>> 0, a[1] >>> 0, (a[1] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case '__aeabi_memclr': case '__aeabi_memclr4': case '__aeabi_memclr8': if (a[1]) m8.fill(0, a[0] >>> 0, (a[0] >>> 0) + (a[1] >>> 0)); break;
    case '__aeabi_memset': case '__aeabi_memset4': case '__aeabi_memset8': if (a[1]) m8.fill(a[2] & 255, a[0] >>> 0, (a[0] >>> 0) + (a[1] >>> 0)); break;
    case '__memset_chk': if (a[2]) m8.fill(a[1] & 255, a[0] >>> 0, (a[0] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case 'memchr': { const p = a[0] >>> 0, c = a[1] & 255, k = a[2] >>> 0; ret = 0; for (let i = 0; i < k; i++) if (m8[p + i] === c) { ret = p + i; break; } break; }
    case '__strlen_chk': return this.libc('strlen');
    case '__strcpy_chk': return this.libc('strcpy');
    case '__strcat_chk': return this.libc('strcat');
    case '__strncat_chk': return this.libc('strncat');
    case '__strchr_chk': return this.libc('strchr');
    case 'snprintf': case 'vsnprintf': case '__vsnprintf_chk': case '__vsprintf_chk': {
      let buf = a[0] >>> 0, cap, s;
      if (n === 'snprintf') { cap = a[1] >>> 0; s = this.format(a[2] >>> 0, 3, 0); }
      else if (n === 'vsnprintf') { cap = a[1] >>> 0; s = this.format(a[2] >>> 0, 0, a[3] >>> 0); }
      else if (n === '__vsnprintf_chk') { const x = vm.args(6); cap = a[1] >>> 0; s = this.format(x[4] >>> 0, 0, x[5] >>> 0); }
      else { const x = vm.args(5); cap = 0x7fffffff; s = this.format(x[3] >>> 0, 0, x[4] >>> 0); }
      if (cap) { const k = Math.min(s.length, cap - 1); m8.set(s.subarray(0, k), buf); m8[buf + k] = 0; }
      ret = s.length; break;
    }
    case 'vasprintf': { const s = this.format(a[1] >>> 0, 0, a[2] >>> 0); const p = this.malloc(s.length + 1); m8.set(s, p); m8[p + s.length] = 0; m32[a[0] >> 2] = p; ret = s.length; break; }
    case 'fprintf': case 'vfprintf': if (this.opts.logPrintf) this.opts.log(decKr(this.format(a[1] >>> 0, 2, n === 'vfprintf' ? a[2] >>> 0 : 0))); break;
    case 'fputc': ret = a[0]; break;
    case '__android_log_print': if (this.opts.logPrintf) this.opts.log('[' + latin1(vm.cstr(a[1])) + '] ' + decKr(this.format(a[2] >>> 0, 3, 0))); break;
    case '__assert2': throw new Error('assert failed: ' + latin1(vm.cstr(a[0])) + ':' + a[1] + ' ' + latin1(vm.cstr(a[3])));
    case 'posix_memalign': { const al = a[1] >>> 0, p = this.malloc((a[2] >>> 0) + al); const q = (p + al - 1) & ~(al - 1); m32[a[0] >> 2] = q; break; }
    case 'pthread_once': if (m32[a[0] >> 2] === 0) { m32[a[0] >> 2] = 1; vm.call(a[1], []); } break;
    case 'pthread_key_delete': break;
    case 'labs': ret = Math.abs(a[0]) | 0; break;
    case 'ceilf': { const fb = new Float32Array(new Int32Array([a[0]]).buffer)[0]; ret = new Int32Array(new Float32Array([Math.ceil(fb)]).buffer)[0]; break; }
    case 'strtol': case 'strtoul': case 'strtoll': case 'strtoull': case 'strtod': {
      const s = latin1(vm.cstr(a[0]));
      const mm = n === 'strtod' ? /^\s*[-+]?(\d+\.?\d*([eE][-+]?\d+)?|\.\d+([eE][-+]?\d+)?|inf(inity)?|nan)/i.exec(s)
        : (a[2] === 16 || a[2] === 0) ? /^\s*[-+]?(0[xX][0-9a-fA-F]+|\d+)/.exec(s) : /^\s*[-+]?\d+/.exec(s);
      const txt = mm ? mm[0] : '';
      if (a[1]) m32[a[1] >> 2] = (a[0] >>> 0) + txt.length;
      if (n === 'strtod') { u32d[0] = 0; f64[0] = txt ? parseFloat(txt) : 0; r[0] = u32d[0]; r[1] = u32d[1]; return; }
      let v = 0n;
      if (txt) { const tt = txt.trim(); const neg = tt[0] === '-'; const body = tt.replace(/^[-+]/, ''); v = BigInt(/^0[xX]/.test(body) ? body : (a[2] && a[2] !== 10 && a[2] !== 16 ? parseInt(body, a[2]) : body)); if (neg) v = -v; }
      if (n === 'strtoll' || n === 'strtoull') { const b = BigInt.asUintN(64, v); r[0] = Number(b & 0xffffffffn) | 0; r[1] = Number(b >> 32n) | 0; return; }
      ret = Number(BigInt.asIntN(32, v)); break;
    }
    case 'syscall': ret = -1; this.setErrno(38); break;
    case 'dl_unwind_find_exidx': ret = vm.exidx ? vm.exidx[0] : 0; if (a[1]) m32[a[1] >> 2] = vm.exidx ? vm.exidx[1] / 8 : 0; break;
    case 'sendto': case 'recvfrom': ret = -1; break;
    case 'wcslen': { let k = 0; while (m32[(a[0] >> 2) + k]) k++; ret = k; break; }
    case 'wmemcpy': case 'wmemmove': if (a[2]) m8.copyWithin(a[0] >>> 0, a[1] >>> 0, (a[1] >>> 0) + 4 * (a[2] >>> 0)); ret = a[0]; break;
    case 'wmemset': for (let k = 0; k < (a[2] >>> 0); k++) m32[(a[0] >> 2) + k] = a[1]; ret = a[0]; break;
    case 'wmemchr': { ret = 0; for (let k = 0; k < (a[2] >>> 0); k++) if (m32[(a[0] >> 2) + k] === a[1]) { ret = (a[0] >>> 0) + 4 * k; break; } break; }
    case 'wmemcmp': { ret = 0; for (let k = 0; k < (a[2] >>> 0); k++) { const x = m32[(a[0] >> 2) + k], y = m32[(a[1] >> 2) + k]; if (x !== y) { ret = x < y ? -1 : 1; break; } } break; }
    case 'memcmp': { const n2 = a[2] >>> 0; ret = 0; for (let i = 0; i < n2; i++) { const d = m8[(a[0] >>> 0) + i] - m8[(a[1] >>> 0) + i]; if (d) { ret = d; break; } } break; }
    case 'strlen': { const p = a[0] >>> 0; let e = p; while (m8[e]) e++; ret = e - p; break; }
    case 'strcpy': { const d = a[0] >>> 0, s = a[1] >>> 0; let i = 0; for (;;) { const c = m8[s + i]; m8[d + i] = c; i++; if (!c) break; } ret = a[0]; break; }
    case 'strncpy': { const d = a[0] >>> 0, s = a[1] >>> 0, k = a[2] >>> 0; let i = 0; for (; i < k && m8[s + i]; i++) m8[d + i] = m8[s + i]; for (; i < k; i++) m8[d + i] = 0; ret = a[0]; break; }
    case 'strcat': { const d = a[0] >>> 0, s = a[1] >>> 0; let e = d; while (m8[e]) e++; let i = 0; for (;;) { const c = m8[s + i]; m8[e + i] = c; i++; if (!c) break; } ret = a[0]; break; }
    case 'strncat': { const d = a[0] >>> 0, s = a[1] >>> 0, k = a[2] >>> 0; let e = d; while (m8[e]) e++; let i = 0; for (; i < k && m8[s + i]; i++) m8[e + i] = m8[s + i]; m8[e + i] = 0; ret = a[0]; break; }
    case 'strcmp': case 'strncmp': {
      const x = a[0] >>> 0, y = a[1] >>> 0, lim = n === 'strncmp' ? a[2] >>> 0 : 0x7fffffff; ret = 0;
      for (let i = 0; i < lim; i++) { const c1 = m8[x + i], c2 = m8[y + i]; if (c1 !== c2) { ret = c1 - c2; break; } if (!c1) break; }
      break;
    }
    case 'strchr': { const p = a[0] >>> 0, c = a[1] & 255; let i = p; ret = 0; for (;;) { if (m8[i] === c) { ret = i; break; } if (!m8[i]) break; i++; } break; }
    case 'strstr': { const x = latin1(vm.cstr(a[0])), y = latin1(vm.cstr(a[1])); const i = x.indexOf(y); ret = i >= 0 ? (a[0] >>> 0) + i : 0; break; }
    case 'sprintf': case 'vsprintf': { const s = this.format(a[1] >>> 0, 2, n === 'vsprintf' ? a[2] >>> 0 : 0); m8.set(s, a[0] >>> 0); m8[(a[0] >>> 0) + s.length] = 0; ret = s.length; break; }
    case 'printf': case 'vprintf': if (this.opts.logPrintf) this.opts.log(decKr(this.format(a[0] >>> 0, 1, n === 'vprintf' ? a[1] >>> 0 : 0))); break;
    case 'puts': if (this.opts.logPrintf) this.opts.log(decKr(vm.cstr(a[0]))); break;
    case 'putchar': ret = a[0]; break;
    case 'time': ret = Math.floor(this.now() / 1000); if (a[0]) m32[a[0] >> 2] = ret; break;
    case 'gettimeofday': { const t = this.now(); m32[a[0] >> 2] = Math.floor(t / 1000); m32[(a[0] >> 2) + 1] = Math.floor((t % 1000) * 1000); break; }
    case 'localtime': {
      const d = new Date(m32[a[0] >> 2] * 1000);
      const p = this.tmbuf || (this.tmbuf = this.malloc(44));
      const jan1 = new Date(d.getFullYear(), 0, 1);
      [d.getSeconds(), d.getMinutes(), d.getHours(), d.getDate(), d.getMonth(), d.getFullYear() - 1900, d.getDay(),
        Math.floor((new Date(d.getFullYear(), d.getMonth(), d.getDate()) - jan1) / 864e5), 0, -d.getTimezoneOffset() * 60, 0]
        .forEach((v, i) => { m32[(p >> 2) + i] = v; });
      ret = p; break;
    }
    case 'ceil': { u32d[0] = a[0]; u32d[1] = a[1]; f64[0] = Math.ceil(f64[0]); r[0] = u32d[0]; r[1] = u32d[1]; return; }
    case 'fopen': {
      const path = latin1(vm.cstr(a[0])), mode = latin1(vm.cstr(a[1])), key = 'file:' + normPath(path);
      if (this.opts.logFiles) this.opts.log('fopen ' + path + ' ' + mode);
      const exists = this.store[key] !== undefined;
      if (mode[0] === 'r' && !exists) { ret = 0; this.setErrno(2); break; }
      let data = exists ? this.store[key] : new Uint8Array(0);
      if (mode[0] === 'w') data = new Uint8Array(0);
      if (mode[0] !== 'r' && (mode[0] === 'w' || !exists)) this.store[key] = data;
      const h = ++this.nfh;
      this.fh.set(h, { key, pos: mode[0] === 'a' ? data.length : 0, write: mode[0] !== 'r' || mode.includes('+'), dirty: mode[0] === 'w' || (mode[0] === 'a' && !exists), eof: false });
      ret = h; break;
    }
    case 'fread': {
      const f = this.fh.get(a[3]); if (!f) { ret = 0; break; }
      const d = this.store[f.key] || new Uint8Array(0), size = a[1] >>> 0, cnt = a[2] >>> 0, want = size * cnt;
      const chunk = d.subarray(f.pos, f.pos + want); m8.set(chunk, a[0] >>> 0); f.pos += chunk.length;
      if (chunk.length < want) f.eof = true;
      ret = size ? Math.floor(chunk.length / size) : 0; break;
    }
    case 'fwrite': {
      const f = this.fh.get(a[3]); if (!f) { ret = 0; break; }
      const size = a[1] >>> 0, cnt = a[2] >>> 0, k = size * cnt;
      let d = this.store[f.key] || new Uint8Array(0);
      if (f.pos + k > d.length) { const nd = new Uint8Array(f.pos + k); nd.set(d); d = nd; }
      d.set(m8.subarray(a[0] >>> 0, (a[0] >>> 0) + k), f.pos); f.pos += k; this.store[f.key] = d; f.dirty = true; ret = cnt; break;
    }
    case 'fseek': {
      const f = this.fh.get(a[0]); if (!f) { ret = -1; break; }
      const len = (this.store[f.key] || []).length;
      f.pos = a[2] === 0 ? a[1] : a[2] === 1 ? f.pos + a[1] : len + a[1]; f.eof = false; ret = 0; break;
    }
    case 'ftell': { const f = this.fh.get(a[0]); ret = f ? f.pos : -1; break; }
    case 'feof': { const f = this.fh.get(a[0]); ret = f && f.eof ? 1 : 0; break; }
    case 'fflush': break;
    case 'fclose': { const f = this.fh.get(a[0]); this.fh.delete(a[0]); if (f && f.dirty) this.persist(f.key); break; }
    case 'access': ret = this.store['file:' + normPath(latin1(vm.cstr(a[0])))] !== undefined ? 0 : -1; break;
    case 'stat': {
      const d = this.store['file:' + normPath(latin1(vm.cstr(a[0])))];
      if (d === undefined) { ret = -1; this.setErrno(2); break; }
      m8.fill(0, a[1] >>> 0, (a[1] >>> 0) + 104); m32[((a[1] >>> 0) + 16) >> 2] = 0x81b6; m32[((a[1] >>> 0) + 48) >> 2] = d.length; break;
    }
    case 'unlink': { const k = 'file:' + normPath(latin1(vm.cstr(a[0]))); if (this.store[k] !== undefined) { delete this.store[k]; this.persist(k); } else ret = -1; break; }
    case 'rename': {
      const x = 'file:' + normPath(latin1(vm.cstr(a[0]))), y = 'file:' + normPath(latin1(vm.cstr(a[1])));
      if (this.store[x] === undefined) { ret = -1; break; }
      this.store[y] = this.store[x]; delete this.store[x]; this.persist(x); this.persist(y); break;
    }
    case '__errno': if (!this.errnoAddr) this.errnoAddr = this.malloc(4); ret = this.errnoAddr; break;
    case 'socket': case 'connect': case 'send': case 'recv': case 'select': case 'shutdown': case 'fcntl': ret = -1; this.setErrno(101); break;
    case 'inet_addr': ret = -1; break;
    case 'close': break;
    case 'pthread_mutex_init': case 'pthread_mutex_destroy': case 'pthread_mutex_lock': case 'pthread_mutex_unlock':
    case 'pthread_cond_broadcast': case 'pthread_cond_wait': break;
    case 'pthread_key_create': m32[a[0] >> 2] = ++this.nkey; break;
    case 'pthread_getspecific': ret = this.tls.get(a[0]) || 0; break;
    case 'pthread_setspecific': this.tls.set(a[0], a[1]); break;
    case '__cxa_atexit': case '__aeabi_atexit': case '__cxa_finalize': break;
    case 'raise': case 'abort': case 'exit': case '__stack_chk_fail': case '__cxa_begin_cleanup': case '__cxa_type_match':
    case '__cxa_call_unexpected': case '__gnu_Unwind_Find_exidx':
      throw new Error(n + ' called from ' + vm.where(r[14] >>> 0) + ' < ' + vm.backtrace(4).join(' < '));
    default: throw new Error('unimplemented libc ' + n + ' (from ' + vm.where(r[14] >>> 0) + ')');
  }
  r[0] = ret;
};
P.setErrno = function (e) { if (!this.errnoAddr) this.errnoAddr = this.malloc(4); this.vm.m32[this.errnoAddr >> 2] = e; };
function normPath(p) { return p.replace(/\/+/g, '/'); }
P.persist = function (key) { if (this.opts.onSave) this.opts.onSave(key, this.store[key] === undefined ? null : this.store[key]); };
P.now = function () { return this.opts.now ? this.opts.now() : Date.now(); };

/* printf family; va = pointer to va_list (0: arguments in registers/stack starting at index argi) */
P.format = function (fmtp, argi, va) {
  const vm = this.vm, m32 = vm.m32, fmt = vm.cstr(fmtp);
  let k = argi, regs = null, vp = va;
  const next = () => { if (va) { const v = vm.rd32(vp); vp += 4; return v; } if (!regs) regs = vm.args(argi + 32); return regs[k++]; };
  const next64 = () => {
    if (va) { vp = (vp + 7) & ~7; const lo = vm.rd32(vp), hi = vm.rd32(vp + 4); vp += 8; return [lo, hi]; }
    if (!regs) regs = vm.args(argi + 32); if (k & 1) k++; const lo = regs[k], hi = regs[k + 1]; k += 2; return [lo, hi];
  };
  const out = [];
  const push = s => { if (typeof s === 'string') for (let i = 0; i < s.length; i++) out.push(s.charCodeAt(i) & 255); else for (let i = 0; i < s.length; i++) out.push(s[i]); };
  for (let i = 0; i < fmt.length; i++) {
    const c = fmt[i];
    if (c !== 37) { out.push(c); continue; }
    let j = i + 1, flags = '', width = '', prec = null, len = '';
    while ('-0 +#'.includes(String.fromCharCode(fmt[j]))) flags += String.fromCharCode(fmt[j++]);
    if (fmt[j] === 42) { width = String(next() | 0); j++; } else while (fmt[j] >= 48 && fmt[j] <= 57) width += String.fromCharCode(fmt[j++]);
    if (fmt[j] === 46) { j++; prec = ''; if (fmt[j] === 42) { prec = String(next() | 0); j++; } else while (fmt[j] >= 48 && fmt[j] <= 57) prec += String.fromCharCode(fmt[j++]); }
    while (fmt[j] === 108 || fmt[j] === 104 || fmt[j] === 76 || fmt[j] === 122 || fmt[j] === 106 || fmt[j] === 116) len += String.fromCharCode(fmt[j++]);
    const conv = String.fromCharCode(fmt[j]); i = j;
    if (conv === '%') { out.push(37); continue; }
    let s;
    if ('fFeEgG'.includes(conv)) {
      const [lo, hi] = next64(); u32d[0] = lo; u32d[1] = hi; const d = f64[0]; const p = prec === null || prec === '' ? 6 : +prec;
      if (conv === 'f' || conv === 'F') s = d.toFixed(p);
      else if (conv === 'e' || conv === 'E') { s = d.toExponential(p).replace(/e([+-])(\d)$/, 'e$10$2'); if (conv === 'E') s = s.toUpperCase(); }
      else { s = String(Number(d.toPrecision(p || 1))); }
      if (flags.includes('+') && d >= 0) s = '+' + s;
    } else if (len === 'll' || len === 'L' || len === 'j' || len === 'q') {
      const [lo, hi] = next64(); let v = (BigInt(hi) << 32n) | BigInt(lo >>> 0);
      if (conv === 'd' || conv === 'i') v = BigInt.asIntN(64, v);
      s = conv === 'x' ? v.toString(16) : conv === 'X' ? v.toString(16).toUpperCase() : v.toString();
    } else {
      const v = next();
      switch (conv) {
        case 'd': case 'i': s = String(len === 'hh' ? (v << 24 >> 24) : len === 'h' ? (v << 16 >> 16) : v | 0); if (flags.includes('+') && (v | 0) >= 0) s = '+' + s; break;
        case 'u': s = String(len === 'hh' ? v & 255 : len === 'h' ? v & 0xffff : v >>> 0); break;
        case 'x': s = (v >>> 0).toString(16); break;
        case 'X': s = (v >>> 0).toString(16).toUpperCase(); break;
        case 'o': s = (v >>> 0).toString(8); break;
        case 'c': s = [v & 255]; break;
        case 's': s = v ? vm.cstr(v) : [40, 110, 117, 108, 108, 41]; if (prec !== null && prec !== '') s = s.slice(0, +prec); break;
        case 'p': s = '0x' + (v >>> 0).toString(16); break;
        default: s = '';
      }
      if (prec !== null && prec !== '' && 'diuxXo'.includes(conv)) {
        const neg = typeof s === 'string' && s[0] === '-'; let digits = neg ? s.slice(1) : s;
        if (digits.length < +prec) digits = '0'.repeat(+prec - digits.length) + digits;
        if (+prec === 0 && digits === '0') digits = '';
        s = (neg ? '-' : '') + digits;
      }
    }
    const L = s.length, w = +width || 0;
    if (L < w) {
      const pad = w - L;
      if (flags.includes('-')) { push(s); for (let q = 0; q < pad; q++) out.push(32); continue; }
      if (flags.includes('0') && conv !== 's' && conv !== 'c' && typeof s === 'string' && prec === null) {
        const sign = (s[0] === '-' || s[0] === '+') ? s[0] : ''; s = sign + '0'.repeat(pad) + s.slice(sign.length);
      } else for (let q = 0; q < pad; q++) out.push(32);
    }
    push(s);
  }
  return Uint8Array.from(out);
};

/* ---------------------------------------------------------------- JNI */
P.jni = function (i) {
  const vm = this.vm, r = vm.r, a = vm.args(5);
  let ret = 0;
  if (i === 4) ret = 0x10006;                                                // GetVersion
  else if (i === 6) ret = this.newObj({ t: 'Class', name: latin1(vm.cstr(a[1])) });   // FindClass
  else if (i === 15 || i === 16 || i === 17 || i === 228) ret = 0;          // exceptions
  else if (i === 21) ret = this.pin(a[1]);                                  // NewGlobalRef (never freed)
  else if (i === 25) ret = a[1];                                            // NewLocalRef
  else if (i === 22 || i === 26 || i === 19) ret = 0;
  else if (i === 23) { this.release(a[1]); ret = 0; }                     // DeleteLocalRef
  else if (i === 20) ret = a[1];
  else if (i === 31) { const o = this.objs.get(a[1]); ret = this.newObj({ t: 'Class', name: o ? (o.cls || o.t) : '?' }); }
  else if (i === 33 || i === 113 || i === 94 || i === 144) {               // Get(Static)MethodID / FieldID
    const key = (i === 94 || i === 144 ? 'F|' : 'M|') + latin1(vm.cstr(a[2])) + '|' + latin1(vm.cstr(a[3]));
    if (!this.mids.has(key)) { this.methods.push(key); this.mids.set(key, this.methods.length); }
    ret = this.mids.get(key);
  } else if ((i >= 34 && i <= 63) || (i >= 114 && i <= 143)) {             // Call(Static)<T>Method[V|A]
    const base = i < 114 ? 34 : 114, variant = (i - base) % 3;
    const [, name, sig] = this.methods[a[2] - 1].split('|');
    const { params, ret: rt } = jsig(sig);
    const vals = [];
    if (variant === 0) {
      const raw = vm.args(3 + 2 * params.length + 2); let j = 3;
      // C varargs: float is promoted to double (8-byte aligned pair)
      for (const p of params) { if (p === 'J' || p === 'D' || p === 'F') { if (j & 1) j++; vals.push(p === 'F' ? d2fbits(raw[j], raw[j + 1]) : [raw[j], raw[j + 1]]); j += 2; } else vals.push(raw[j++]); }
    } else {
      let p2 = a[3] >>> 0;
      for (const p of params) {
        if (variant === 1) { if (p === 'J' || p === 'D' || p === 'F') { p2 = (p2 + 7) & ~7; vals.push(p === 'F' ? d2fbits(vm.rd32(p2), vm.rd32(p2 + 4)) : [vm.rd32(p2), vm.rd32(p2 + 4)]); p2 += 8; } else { vals.push(vm.rd32(p2)); p2 += 4; } }
        else { vals.push(p === 'J' || p === 'D' ? [vm.rd32(p2), vm.rd32(p2 + 4)] : vm.rd32(p2)); p2 += 8; }
      }
    }
    this.curThis = a[1];
    const v = this.java(name, sig, vals);
    if (rt === 'J' || rt === 'D') { const pair = Array.isArray(v) ? v : [v | 0, Math.floor((v || 0) / 4294967296)]; r[0] = pair[0]; r[1] = pair[1]; return; }
    ret = v === undefined || v === null ? 0 : (v === true ? 1 : v === false ? 0 : v);
  } else if ((i >= 95 && i <= 103) || (i >= 145 && i <= 153)) {            // Get(Static)<T>Field
    const [, name] = this.methods[a[2] - 1].split('|');
    ret = this.field(name, a[1]);
  } else if ((i >= 104 && i <= 112) || (i >= 154 && i <= 162)) ret = 0;    // Set...Field
  else if (i === 163) ret = this.newObj({ t: 'String', s: decU16(vm.m8.slice(a[1] >>> 0, (a[1] >>> 0) + 2 * a[2])) });   // NewString
  else if (i === 164) ret = this.str(a[1]).length;                          // GetStringLength
  else if (i === 165) { const s = this.str(a[1]); const p = this.malloc(2 * s.length + 2); for (let k = 0; k < s.length; k++) vm.m16[(p >> 1) + k] = s.charCodeAt(k); vm.m16[(p >> 1) + s.length] = 0; ret = p; }
  else if (i === 166 || i === 170) this.free(a[2]);
  else if (i === 167) ret = this.newObj({ t: 'String', s: decUtf8(vm.cstr(a[1])) });   // NewStringUTF (modified UTF-8)
  else if (i === 168) ret = utf8(this.str(a[1])).length;                   // GetStringUTFLength
  else if (i === 169) { const b = utf8(this.str(a[1])); const p = this.malloc(b.length + 1); vm.m8.set(b, p); vm.m8[p + b.length] = 0; if (a[2]) vm.m8[a[2] >>> 0] = 1; ret = p; }
  else if (i === 171) { const o = this.objs.get(a[1]); ret = !o ? 0 : o.t === 'oarray' ? o.items.length : o.len; }
  else if (i === 172) ret = this.newObj({ t: 'oarray', items: new Array(a[1]).fill(a[3]) });
  else if (i === 173) ret = this.objs.get(a[1]).items[a[2]] || 0;
  else if (i === 174) this.objs.get(a[1]).items[a[2]] = a[3];
  else if (i >= 175 && i <= 182) ret = this.newArray('ZBCSIJFD'[i - 175], null, a[1]);
  else if (i >= 183 && i <= 190) { if (a[2]) vm.m8[a[2] >>> 0] = 0; ret = this.objs.get(a[1]).addr; }
  else if (i >= 191 && i <= 198) ret = 0;
  else if (i >= 199 && i <= 214) {                                         // Get/Set<T>ArrayRegion
    const sz = [1, 1, 2, 2, 4, 8, 4, 8][(i - 199) & 7], o = this.objs.get(a[1]), buf = a[4] >>> 0, off = a[2] * sz, len = a[3] * sz;
    if (i <= 206) vm.m8.copyWithin(buf, o.addr + off, o.addr + off + len);
    else vm.m8.copyWithin(o.addr + off, buf, buf + len);
  }
  else if (i === 215 || i === 216) ret = 0;                                // (Un)RegisterNatives
  else if (i === 222) { if (a[2]) vm.m8[a[2] >>> 0] = 0; ret = this.objs.get(a[1]).addr; }   // GetPrimitiveArrayCritical
  else if (i === 223) ret = 0;
  else if (i === 219) { vm.m32[a[1] >> 2] = this.jvm; ret = 0; }            // GetJavaVM
  else throw new Error('unimplemented JNI function #' + i + ' (from ' + vm.where(r[14] >>> 0) + ')');
  r[0] = ret;
};

P.field = function (name) { if (this.opts.log) this.opts.log('field? ' + name); return 0; };

/* libc functions this game needs on top of the shared set */
P.libc = function (n) {
  const r = this.vm.r;
  const step = () => { this.rnd = (this.rnd * 0x5DEECE66Dn + 0xBn) & 0xFFFFFFFFFFFFn; return this.rnd; };
  switch (n) {
    case 'srand48': this.rnd = (BigInt(r[0] >>> 0) << 16n) | 0x330En; return;
    case 'lrand48': r[0] = Number(step() >> 17n); return;
    case 'arc4random': {                         // has its own state: the game calls srand48(time) right before it
      if (!this.opts.seed) { r[0] = (Math.random() * 4294967296) | 0; return; }
      let x = this.arc === undefined ? this.opts.seed | 1 : this.arc; x ^= x << 13; x ^= x >>> 17; x ^= x << 5; this.arc = x; r[0] = x; return;
    }
  }
  return this.libcBase(n);
};

/* ---------------------------------------------------------------- the Java side */
const enc = utf8('seedPoint');
// Cash items are free: buying never lowers the seed points (RemoveSeedPoint below) and the balance never starts under this
const FREE_POINT = 50000;
P.getPoint = function () { const b = this.store.seedPoint; return Math.max(FREE_POINT, b && b.length >= 13 ? new DataView(b.buffer, b.byteOffset).getInt32(9) : 0); };
P.savePoint = function (v) { const b = new Uint8Array(13); b.set(enc); new DataView(b.buffer).setInt32(9, v); this.store.seedPoint = b; this.persist('seedPoint'); };
P.java = function (name, sig, v) {
  const O = this.opts, S = this.store;
  if (this.trace) this.trace(name, v, sig);
  switch (name) {
    // NdkResourceManager
    case 'getResourceID': { const o = this.res.get(this.str(v[0])); if (!o && O.log) O.log('no resource ' + this.str(v[0])); return o ? o.id : 0; }
    case 'getResourceSize': { const o = this.res.get(this.str(v[0])); return o ? o.size : 0; }
    case 'loadResourceToBytes': {
      const o = this.resById[v[0]]; if (!o) return 0;
      const d = O.assets[o.path], h = this.newArray('B', d.length === v[2] ? d : d.subarray(0, v[2]), v[2]);
      this.vm.call(this.vm.sym.Java_ch_seed_two_ndk_Memory_callNativePushData, [this.env, this.cls, v[1], h]);
      return 0;
    }
    // NdkFileManager
    case 'openFile': { const id = this.files.size + 1; this.files.set(id, this.str(v[0])); return id; }
    case 'closeFile': return this.files.delete(v[0]) ? 1 : 0;
    case 'isExist': return S[this.str(v[0])] ? 1 : 0;
    case 'getFileSize': { const b = S[this.str(v[0])]; return b ? b.length : 0; }
    case 'deleteFile': { const k = this.str(v[0]); if (!S[k]) return 0; delete S[k]; this.persist(k); return 1; }
    case 'readFromFile': { const b = S[this.files.get(v[0])]; return b ? this.newArray('B', b) : this.newArray('B', null, 4); }
    case 'writeToFile': { const k = this.files.get(v[0]); S[k] = this.arrBytes(v[1]); this.persist(k); return 1; }
    // NdkSoundManager
    case 'getSoundIndex': { const s = this.str(v[0]); const e = EFF.indexOf(s); if (e >= 0) return 50 + e; const b = BGM.indexOf(s); return b >= 0 ? b + 1 : -1; }
    case 'playSound': { const i = v[0] << 24 >> 24; const nm = i >= 50 ? EFF[i - 50] : BGM[i - 1]; if (nm && O.onSound) O.onSound(nm, i < 50, !!v[1]); return 0; }
    case 'stopSound': if (O.onSound) O.onSound(null); return 0;
    case 'getVolume': return this.volume;
    case 'getMaxVolume': return 15;
    case 'setVolume': this.volume = v[0]; if (O.onVolume) O.onVolume(v[0] / 15); return 0;
    case 'vibe': if (O.onVibe) O.onVibe(v[0] * 100); return 0;
    case 'setSleepTime': this.sleepTime = v[0]; return 0;
    // NdkEventManager: seed points. A "purchase" grants the points at once; nothing is charged and nothing is sent.
    case 'getSeedPoint': return this.getPoint();
    case 'saveSeedPoint': this.savePoint(v[0]); return 0;
    case 'popUpInAppBilling': this.pendingPoints = (this.pendingPoints || 0) + v[0]; return 0;
    // online features that no longer exist: do nothing
    case 'requestSponsorPayPoints': case 'showSponsorPayButton': case 'closeSponsorPayButton': return 0;
    case 'registerAchievement': case 'registerScore': return 0;
    case 'setMainState': this.mainState = [v[0], v[1]]; if (O.onState) O.onState(v[0], v[1]); return 0;
    default: if (O.log) O.log('java? ' + name + sig); return 0;
  }
};

/* ---------------------------------------------------------------- lifecycle */
P.nat = function (n, ...args) {
  this.natDepth++;
  try { return this.vm.call(this.vm.sym['Java_ch_seed_two_' + n], [this.env, this.cls, ...args]); }
  finally { if (--this.natDepth === 0) this.releaseLocals(); }
};
P.boot = function (korean) {
  for (const f of this.vm.initArray) this.vm.call(f, []);
  this.nat('ndk_NdkResourceManager_initNdkResource');
  this.nat('ndk_NdkLocale_setLocaleToNdk', korean === false ? 0 : 1);
  this.nat('SeedTwoActivity_startGame', this.activity);
  this.nat('ndk_NdkGraphicManager_initNdkGL');
  this.booted = true;
};
/* ChGLSurfaceView.onDrawFrame: deliver the one pending touch event, then run the timer callback */
// frames per second, once a second like the original: the game uses it to time long presses
P.frameRate = function (n) { this.nat('ndk_NdkEventManager_updateFrameRate', n | 0); };
P.tick = function () {
  if (this.pendingPoints) {
    const p = Math.min(MAX_POINT, this.getPoint() + this.pendingPoints); this.pendingPoints = 0;
    this.nat('ndk_NdkEventManager_setSeedPointToGame', p); this.savePoint(p);
    if (this.opts.onPurchase) this.opts.onPurchase(p);
  }
  if (this.q && this.q.length) { const e = this.q.shift(); this.nat('ndk_NdkInputManager_callNativeHandleCletEvent', e[0], e[1], e[2], GW, GH); }
  this.draws.length = 0; this.frame = null;
  this.nat('ndk_NdkGraphicManager_timercallback');
  return this.frame;
};
/* action: 0 down, 1 up, 2 move (MotionEvent); x, y in 800x480. Moves are merged so that taps are never lost. */
P.touch = function (action, x, y) {
  const q = this.q || (this.q = []); x |= 0; y |= 0;
  const l = q[q.length - 1];
  if (action === 2 && l && l[0] === 2) { l[1] = x; l[2] = y; } else q.push([action, x, y]);
};
SeedGame.GW = GW; SeedGame.GH = GH;
return SeedGame;
})();
if (typeof module !== 'undefined') module.exports = SeedGame;
