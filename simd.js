/* VFPv3 + Advanced SIMD (NEON) for ArmVM.  Instructions are given in ARM encoding
   (Thumb encodings are converted by simdWord()).  Register file: 32 x 64-bit D registers,
   S0-S31 alias D0-D15, Q0-Q15 alias D pairs. */
'use strict';
(function () {
const ArmVM = (typeof ARMVM !== 'undefined') ? ARMVM : require('./armvm.js');
const P = ArmVM.prototype;
const fr = Math.fround;
const tmpF32 = new Float32Array(1), tmpU32 = new Uint32Array(tmpF32.buffer);
const tmpF64 = new Float64Array(1), tmpU64 = new Uint32Array(tmpF64.buffer);

P.initVFP = function () {
  this.vb = new ArrayBuffer(256);
  this.vU32 = new Uint32Array(this.vb); this.vI32 = new Int32Array(this.vb);
  this.vF32 = new Float32Array(this.vb); this.vF64 = new Float64Array(this.vb);
  this.vU8 = new Uint8Array(this.vb); this.vI8 = new Int8Array(this.vb);
  this.vU16 = new Uint16Array(this.vb); this.vI16 = new Int16Array(this.vb);
  this.fpscr = 0;
};

function undef(w) { const e = new Error('unsupported VFP/NEON instruction ' + (w >>> 0).toString(16)); e.simdWord = w >>> 0; return e; }

/* rounding helpers */
function f2int(x, unsigned, mode) {     // mode 0 = toward zero, 1 = nearest even
  if (x !== x) return 0;
  let v = mode ? roundEven(x) : Math.trunc(x);
  if (unsigned) { if (v < 0) v = 0; if (v > 4294967295) v = 4294967295; return v >>> 0; }
  if (v < -2147483648) v = -2147483648; if (v > 2147483647) v = 2147483647; return v | 0;
}
function roundEven(x) { const f = Math.floor(x), d = x - f; if (d > 0.5) return f + 1; if (d < 0.5) return f; return (f % 2 === 0) ? f : f + 1; }
/* FPSCR rounding mode (bits 23:22): 0 nearest, 1 +inf, 2 -inf, 3 zero */
function rmode(fpscr, x) {
  switch ((fpscr >>> 22) & 3) { case 0: return roundEven(x); case 1: return Math.ceil(x); case 2: return Math.floor(x); default: return Math.trunc(x); }
}

P.simd = function (w, PCv) {
  if (!this.vb) this.initVFP();
  w |= 0;
  const top = w >>> 24;
  if ((top & 0xfe) === 0xf2) return this.neonDP(w);
  if (top === 0xf4) return this.neonLS(w);
  const cp = (w >> 8) & 15;
  if (cp !== 10 && cp !== 11) throw undef(w);
  const r = this.r, U32 = this.vU32, F32 = this.vF32, F64 = this.vF64;
  const t = (w >> 25) & 7;
  if (t === 6) {
    /* extension register load/store and 64-bit transfers */
    if ((w & 0x0fe00000) === 0x0c400000) {   // VMOV two core <-> (two S | one D)
      const op = (w >> 20) & 1, rt = (w >> 12) & 15, rt2 = (w >> 16) & 15, m = (w & 15), M = (w >> 5) & 1;
      if (cp === 11) { const d = m | (M << 4);
        if (op) { r[rt] = U32[2 * d]; r[rt2] = U32[2 * d + 1]; } else { U32[2 * d] = r[rt]; U32[2 * d + 1] = r[rt2]; }
      } else { const s = (m << 1) | M;
        if (op) { r[rt] = U32[s]; r[rt2] = U32[s + 1]; } else { U32[s] = r[rt]; U32[s + 1] = r[rt2]; }
      }
      return;
    }
    const Pb = (w >> 24) & 1, U = (w >> 23) & 1, D = (w >> 22) & 1, W = (w >> 21) & 1, L = (w >> 20) & 1;
    const rn = (w >> 16) & 15, vd = (w >> 12) & 15, imm8 = w & 255;
    const base = rn === 15 ? (PCv & ~3) : r[rn];
    if (Pb && !W) {                          // VLDR / VSTR
      const a = (base + (U ? 4 * imm8 : -4 * imm8)) >>> 0;
      if (cp === 11) { const d = vd | (D << 4); if (L) { U32[2 * d] = this.rd32(a); U32[2 * d + 1] = this.rd32(a + 4); } else { this.wr32(a, U32[2 * d]); this.wr32(a + 4, U32[2 * d + 1]); } }
      else { const s = (vd << 1) | D; if (L) U32[s] = this.rd32(a); else this.wr32(a, U32[s]); }
      return;
    }
    // VLDM / VSTM / VPUSH / VPOP
    if (Pb === U) throw undef(w);
    let a = (Pb ? base - 4 * imm8 : base) >>> 0;
    if (cp === 11) {
      const d0 = vd | (D << 4), n = imm8 >> 1;
      for (let i = 0; i < n; i++) { const d = d0 + i; if (L) { U32[2 * d] = this.rd32(a); U32[2 * d + 1] = this.rd32(a + 4); } else { this.wr32(a, U32[2 * d]); this.wr32(a + 4, U32[2 * d + 1]); } a = (a + 8) >>> 0; }
    } else {
      const s0 = (vd << 1) | D;
      for (let i = 0; i < imm8; i++) { if (L) U32[s0 + i] = this.rd32(a); else this.wr32(a, U32[s0 + i]); a = (a + 4) >>> 0; }
    }
    if (W) r[rn] = (U ? base + 4 * imm8 : base - 4 * imm8) | 0;
    return;
  }
  if (t !== 7 || (w & 0x01000000)) throw undef(w);
  if (w & 0x10) {
    /* 8/16/32-bit transfers between core and extension registers */
    const L = (w >> 20) & 1, C = (w >> 8) & 1, A = (w >> 21) & 7, rt = (w >> 12) & 15;
    if (!C && A === 0) { const s = (((w >> 16) & 15) << 1) | ((w >> 7) & 1); if (L) r[rt] = U32[s]; else U32[s] = r[rt]; return; }
    if (!C && A === 7) {
      const reg = (w >> 16) & 15;
      if (L) { if (reg !== 1) { r[rt] = reg === 0 ? 0x41023000 : reg === 7 ? 0x11111111 : 0x40000000; return; }
        if (rt === 15) { const f = this.fpscr; this.N = f >>> 31; this.Z = (f >>> 30) & 1; this.C = (f >>> 29) & 1; this.V = (f >>> 28) & 1; } else r[rt] = this.fpscr; }
      else if (reg === 1) this.fpscr = r[rt];
      return;
    }
    if (C) {
      const d = ((w >> 16) & 15) | (((w >> 7) & 1) << 4);
      const opc1 = (w >> 21) & 3, opc2 = (w >> 5) & 3;
      if (!L && (A & 4)) {                    // VDUP (core)
        const B = (w >> 22) & 1, E = (w >> 5) & 1, Q = (w >> 21) & 1, v = r[rt];
        const regs = Q ? 2 : 1;
        for (let k = 0; k < regs; k++) {
          const dd = d + k;
          if (B) for (let i = 0; i < 8; i++) this.vU8[8 * dd + i] = v;
          else if (E) for (let i = 0; i < 4; i++) this.vU16[4 * dd + i] = v;
          else { U32[2 * dd] = v; U32[2 * dd + 1] = v; }
        }
        return;
      }
      let size, idx;
      if (opc1 & 2) { size = 8; idx = ((opc1 & 1) << 2) | opc2; }
      else if (opc2 & 1) { size = 16; idx = ((opc1 & 1) << 1) | (opc2 >> 1); }
      else if (!(opc2 & 2)) { size = 32; idx = opc1 & 1; }
      else throw undef(w);
      if (!L) {
        if (size === 8) this.vU8[8 * d + idx] = r[rt]; else if (size === 16) this.vU16[4 * d + idx] = r[rt]; else U32[2 * d + idx] = r[rt];
      } else {
        const Us = (w >> 23) & 1;
        if (size === 8) r[rt] = Us ? this.vU8[8 * d + idx] : this.vI8[8 * d + idx];
        else if (size === 16) r[rt] = Us ? this.vU16[4 * d + idx] : this.vI16[4 * d + idx];
        else r[rt] = U32[2 * d + idx];
      }
      return;
    }
    throw undef(w);
  }
  /* VFP data processing */
  const dbl = cp === 11;
  const D = (w >> 22) & 1, Nb = (w >> 7) & 1, M = (w >> 5) & 1;
  const vd = (w >> 12) & 15, vn = (w >> 16) & 15, vm = w & 15;
  const d = dbl ? vd | (D << 4) : (vd << 1) | D;
  const n = dbl ? vn | (Nb << 4) : (vn << 1) | Nb;
  const m = dbl ? vm | (M << 4) : (vm << 1) | M;
  const get = dbl ? (i => F64[i]) : (i => F32[i]);
  const set = dbl ? ((i, v) => { F64[i] = v; }) : ((i, v) => { F32[i] = v; });
  const rnd = dbl ? (x => x) : fr;
  const opc1 = ((w >> 23) & 1) << 2 | ((w >> 20) & 3), op6 = (w >> 6) & 1;
  switch (opc1) {
    case 0: { const p = rnd(get(n) * get(m)); set(d, rnd(op6 ? get(d) - p : get(d) + p)); return; }           // VMLA / VMLS
    case 1: { const p = rnd(get(n) * get(m)); set(d, rnd(op6 ? -get(d) - p : -get(d) + p)); return; }        // VNMLA / VNMLS
    case 2: { const p = rnd(get(n) * get(m)); set(d, op6 ? -p : p); return; }                                 // VMUL / VNMUL
    case 3: set(d, rnd(op6 ? get(n) - get(m) : get(n) + get(m))); return;                                     // VADD / VSUB
    case 4: if (!op6) { set(d, rnd(get(n) / get(m))); return; } break;                                       // VDIV
    case 5: case 6: {                                                                                            // VFNMA/VFNMS, VFMA/VFMS (fused)
      const prod = fusedMul(get(n), get(m), dbl);
      let res;
      if (opc1 === 6) res = op6 ? fusedAdd(get(d), -prod.v, prod, dbl, true) : fusedAdd(get(d), prod.v, prod, dbl, false);
      else res = op6 ? fusedAdd(-get(d), -prod.v, prod, dbl, true) : fusedAdd(-get(d), prod.v, prod, dbl, false);
      set(d, res); return;
    }
    case 7: break;
    default: throw undef(w);
  }
  if (opc1 !== 7) throw undef(w);
  const opc2 = (w >> 16) & 15, opc3 = (w >> 6) & 3;
  if (!(opc3 & 1)) {                           // VMOV immediate
    const imm8 = ((w >> 12) & 0xf0) | (w & 15);
    if (dbl) { const hi = ((imm8 & 0x80) << 24) | ((imm8 & 0x40) ? 0x3fc00000 : 0x40000000) | ((imm8 & 0x3f) << 16); U32Set64(U32, d, 0, hi); }
    else U32[d] = ((imm8 & 0x80) << 24) | ((imm8 & 0x40) ? 0x3e000000 : 0x40000000) | ((imm8 & 0x3f) << 19);
    return;
  }
  switch (opc2) {
    case 0: if (opc3 === 1) { if (dbl) { U32[2 * d] = U32[2 * m]; U32[2 * d + 1] = U32[2 * m + 1]; } else U32[d] = U32[m]; return; }   // VMOV reg
      if (dbl) { U32[2 * d] = U32[2 * m]; U32[2 * d + 1] = U32[2 * m + 1] & 0x7fffffff; } else U32[d] = U32[m] & 0x7fffffff; return;    // VABS
    case 1: if (opc3 === 1) { if (dbl) { U32[2 * d] = U32[2 * m]; U32[2 * d + 1] = U32[2 * m + 1] ^ 0x80000000; } else U32[d] = U32[m] ^ 0x80000000; return; } // VNEG
      set(d, rnd(Math.sqrt(get(m)))); return;                                                                                         // VSQRT
    case 2: case 3: {                         // VCVTB / VCVTT (half <-> single)
      const T = (w >> 7) & 1, sm = (vm << 1) | M, sd = (vd << 1) | D;
      if (opc2 === 2) { const h = T ? U32[sm] >>> 16 : U32[sm] & 0xffff; F32[sd] = half2f(h); }
      else { const h = f2half(F32[sm]); U32[sd] = T ? (U32[sd] & 0xffff) | (h << 16) : (U32[sd] & 0xffff0000) | h; }
      return;
    }
    case 4: case 5: {                         // VCMP / VCMPE
      const a = get(d), b = opc2 === 5 ? 0 : get(m);
      let f;
      if (a !== a || b !== b) f = 0x3; else if (a === b) f = 0x6; else if (a < b) f = 0x8; else f = 0x2;
      this.fpscr = (this.fpscr & 0x0fffffff) | (f << 28);
      return;
    }
    case 7:                                   // VCVT double <-> single
      if (opc3 === 3) {
        if (dbl) { const sd = (vd << 1) | D; F32[sd] = F64[m]; }
        else { const dd = vd | (D << 4), sm = (vm << 1) | M; F64[dd] = F32[sm]; }
        return;
      }
      break;
    case 8: {                                 // VCVT int -> float
      const sm = (vm << 1) | M, signed = (w >> 7) & 1;
      const v = signed ? this.vI32[sm] : U32[sm];
      set(d, rnd(v)); return;
    }
    case 12: case 13: {                       // VCVT float -> int
      const signed = opc2 === 13, sd = (vd << 1) | D, rz = (w >> 7) & 1;
      const x = get(m);
      let v;
      if (rz) v = f2int(x, !signed, 0);
      else { const rr = x !== x ? 0 : rmode(this.fpscr, x); v = signed ? (rr < -2147483648 ? -2147483648 : rr > 2147483647 ? 2147483647 : rr | 0) : (rr < 0 ? 0 : rr > 4294967295 ? 4294967295 : rr >>> 0); }
      U32[sd] = v; return;
    }
    case 10: case 11: case 14: case 15: {     // VCVT fixed-point
      const tofixed = opc2 >= 14, unsigned = (w >> 16) & 1, sx = (w >> 7) & 1, size = sx ? 32 : 16;
      const imm = ((w & 15) << 1) | ((w >> 5) & 1), fbits = size - imm;
      const idx = dbl ? d : d;
      if (tofixed) {
        const x = get(idx) * Math.pow(2, fbits);
        let v = Math.trunc(x);
        if (x !== x) v = 0;
        if (size === 16) { if (unsigned) v = Math.max(0, Math.min(65535, v)); else v = Math.max(-32768, Math.min(32767, v)); }
        else v = unsigned ? Math.max(0, Math.min(4294967295, v)) : Math.max(-2147483648, Math.min(2147483647, v));
        if (dbl) { U32[2 * idx] = v; U32[2 * idx + 1] = (!unsigned && v < 0) ? -1 : 0; } else U32[idx] = v;
      } else {
        let raw = dbl ? U32[2 * idx] : U32[idx];
        if (size === 16) raw = unsigned ? raw & 0xffff : (raw << 16) >> 16; else raw = unsigned ? raw >>> 0 : raw | 0;
        set(idx, rnd(raw / Math.pow(2, fbits)));
      }
      return;
    }
  }
  throw undef(w);
};
function U32Set64(U32, d, lo, hi) { U32[2 * d] = lo; U32[2 * d + 1] = hi; }
function fusedMul(a, b, dbl) { return { v: a * b }; }
function fusedAdd(acc, p, prod, dbl, neg) {
  // single precision: a*b exact in double, sum rounded once -> correct; double: approximate (rare)
  return dbl ? acc + p : fr(acc + p);
}
function half2f(h) {
  const s = h >> 15, e = (h >> 10) & 31, f = h & 1023;
  let v;
  if (e === 0) v = f * Math.pow(2, -24); else if (e === 31) v = f ? NaN : Infinity; else v = (1024 + f) * Math.pow(2, e - 25);
  return s ? -v : v;
}
function f2half(x) {
  tmpF32[0] = x; const b = tmpU32[0], s = (b >>> 16) & 0x8000;
  const a = Math.abs(x);
  if (a !== a) return s | 0x7e00;
  if (a >= 65520) return s | 0x7c00;
  if (a < Math.pow(2, -24) / 2) return s;
  const e = Math.floor(Math.log2(a));
  if (e < -14) { const m = roundEven(a / Math.pow(2, -24)); return s | m; }
  let m = roundEven((a / Math.pow(2, e) - 1) * 1024), ee = e + 15;
  if (m === 1024) { m = 0; ee++; }
  if (ee >= 31) return s | 0x7c00;
  return s | (ee << 10) | m;
}

/* ------------------------------------------------------------------ NEON load/store */
P.neonLS = function (w) {
  const r = this.r, U8 = this.vU8;
  const A = (w >> 23) & 1, L = (w >> 21) & 1, rn = (w >> 16) & 15, rm = w & 15;
  const D = (w >> 22) & 1, d = ((w >> 12) & 15) | (D << 4);
  const B = (w >> 8) & 15;
  let addr = r[rn] >>> 0, total = 0;
  const m8 = this.m8;
  const ld = (dd, e, eb, a) => { for (let k = 0; k < eb; k++) U8[8 * dd + e * eb + k] = m8[a + k]; };
  const st = (dd, e, eb, a) => { for (let k = 0; k < eb; k++) m8[a + k] = U8[8 * dd + e * eb + k]; };
  if (!A) {
    const size = (w >> 6) & 3, eb = 1 << size, ne = 8 / eb;
    let nstruct, regs, inc;
    switch (B) {
      case 7: nstruct = 1; regs = 1; inc = 1; break; case 10: nstruct = 1; regs = 2; inc = 1; break;
      case 6: nstruct = 1; regs = 3; inc = 1; break; case 2: nstruct = 1; regs = 4; inc = 1; break;
      case 8: nstruct = 2; regs = 1; inc = 1; break; case 9: nstruct = 2; regs = 1; inc = 2; break; case 3: nstruct = 2; regs = 2; inc = 2; break;
      case 4: nstruct = 3; regs = 1; inc = 1; break; case 5: nstruct = 3; regs = 1; inc = 2; break;
      case 0: nstruct = 4; regs = 1; inc = 1; break; case 1: nstruct = 4; regs = 1; inc = 2; break;
      default: throw undef(w);
    }
    if (nstruct === 1) {
      for (let rr = 0; rr < regs; rr++) for (let e = 0; e < ne; e++) { (L ? ld : st)(d + rr, e, eb, addr); addr += eb; total += eb; }
    } else if (nstruct === 2 && B === 3) {
      for (let rr = 0; rr < 2; rr++) for (let e = 0; e < ne; e++) {
        (L ? ld : st)(d + rr, e, eb, addr); (L ? ld : st)(d + 2 + rr, e, eb, addr + eb); addr += 2 * eb; total += 2 * eb;
      }
    } else {
      for (let e = 0; e < ne; e++) for (let s = 0; s < nstruct; s++) { (L ? ld : st)(d + s * inc, e, eb, addr); addr += eb; total += eb; }
    }
  } else {
    const size = (w >> 10) & 3;
    const n = ((w >> 8) & 3) + 1;
    if (size === 3) {                           // load to all lanes
      if (!L) throw undef(w);
      const sz = (w >> 6) & 3, eb = sz === 3 ? 4 : 1 << sz, T = (w >> 5) & 1;
      const regsPer = n === 1 ? (T ? 2 : 1) : 1, inc = n === 1 ? 1 : (T ? 2 : 1);
      for (let s = 0; s < n; s++) {
        const bytes = m8.slice(addr, addr + eb); addr += eb; total += eb;
        for (let k = 0; k < regsPer; k++) { const dd = n === 1 ? d + k : d + s * inc; for (let e = 0; e < 8 / eb; e++) for (let b = 0; b < eb; b++) U8[8 * dd + e * eb + b] = bytes[b]; }
      }
    } else {                                    // single lane
      const eb = 1 << size, ia = (w >> 4) & 15;
      const idx = size === 0 ? ia >> 1 : size === 1 ? ia >> 2 : ia >> 3;
      const inc = size === 0 ? 1 : size === 1 ? ((ia >> 1) & 1 ? 2 : 1) : ((ia >> 2) & 1 ? 2 : 1);
      for (let s = 0; s < n; s++) { (L ? ld : st)(d + s * inc, idx, eb, addr); addr += eb; total += eb; }
    }
  }
  if (rm !== 15) r[rn] = (rm === 13 ? (r[rn] >>> 0) + total : (r[rn] >>> 0) + (r[rm] >>> 0)) | 0;
};

/* ------------------------------------------------------------------ NEON data processing */
/* lanes are handled as BigInt for uniform 8..64-bit arithmetic (NEON is rare in this code) */
P.lane = function (dd, i, size, signed) {
  let v;
  switch (size) {
    case 8: v = signed ? this.vI8[8 * dd + i] : this.vU8[8 * dd + i]; break;
    case 16: v = signed ? this.vI16[4 * dd + i] : this.vU16[4 * dd + i]; break;
    case 32: v = signed ? this.vI32[2 * dd + i] : this.vU32[2 * dd + i]; break;
    default: { const lo = BigInt(this.vU32[2 * dd + 2 * i] >>> 0), hi = BigInt(this.vU32[2 * dd + 2 * i + 1] >>> 0); const b = (hi << 32n) | lo; return signed ? BigInt.asIntN(64, b) : b; }
  }
  return BigInt(v);
};
P.setLane = function (dd, i, size, v) {
  v = BigInt.asUintN(size, BigInt(v));
  switch (size) {
    case 8: this.vU8[8 * dd + i] = Number(v); return;
    case 16: this.vU16[4 * dd + i] = Number(v); return;
    case 32: this.vU32[2 * dd + i] = Number(v); return;
    default: this.vU32[2 * dd + 2 * i] = Number(v & 0xffffffffn); this.vU32[2 * dd + 2 * i + 1] = Number(v >> 32n);
  }
};
/* lane i of a register group starting at D[d] (Q or wide registers span d, d+1) */
P.glane = function (d, i, size, signed) { const per = 64 / size; return this.lane(d + Math.floor(i / per), i % per, size, signed); };
P.gset = function (d, i, size, v) { const per = 64 / size; this.setLane(d + Math.floor(i / per), i % per, size, v); };
function satS(v, size) { const hi = (1n << BigInt(size - 1)) - 1n, lo = -hi - 1n; return v > hi ? hi : v < lo ? lo : v; }
function satU(v, size) { const hi = (1n << BigInt(size)) - 1n; return v > hi ? hi : v < 0n ? 0n : v; }
const DEFNAN = NaN;
function fnz(x) { return (x !== 0 && Math.abs(x) < 1.1754943508222875e-38) ? (x < 0 ? -0 : 0) : x; }   // flush denormals to zero

P.neonDP = function (w) {
  const U = (w >> 24) & 1, A = (w >> 19) & 31, B = (w >> 8) & 15, Cb = (w >> 4) & 15;
  const D = (w >> 22) & 1, Nb = (w >> 7) & 1, Q = (w >> 6) & 1, M = (w >> 5) & 1;
  const d = ((w >> 12) & 15) | (D << 4), n = ((w >> 16) & 15) | (Nb << 4), m = (w & 15) | (M << 4);
  const self = this, F32 = this.vF32, U32 = this.vU32;
  const regs = Q ? 2 : 1;
  /* run f over every lane of the destination group, reading before writing */
  const map = (size, cnt, f) => { const out = new Array(cnt); for (let i = 0; i < cnt; i++) out[i] = f(i); for (let i = 0; i < cnt; i++) self.gset(d, i, size, out[i]); };
  const fmap = (cnt, f) => {
    const out = new Array(cnt);
    for (let i = 0; i < cnt; i++) { const a = fnz(F32[2 * n + i]), b = fnz(F32[2 * m + i]), c = fnz(F32[2 * d + i]); out[i] = f(a, b, c); }
    for (let i = 0; i < cnt; i++) { const v = out[i]; if (typeof v === 'number') { if (v !== v) U32[2 * d + i] = 0x7fc00000; else F32[2 * d + i] = fnz(fr(v)); } else U32[2 * d + i] = v.bits; }
  };
  const mask = t => ({ bits: t ? 0xffffffff : 0 });

  if (!(A & 16)) {
    /* ---------------- three registers of the same length */
    const sizeb = (w >> 20) & 3, size = 8 << sizeb, cnt = (64 / size) * regs, bit4 = Cb & 1, sz = (w >> 21) & 1;
    const N_ = i => self.glane(n, i, size, !U), M_ = i => self.glane(m, i, size, !U), D_ = i => self.glane(d, i, size, !U);
    const Nu = i => self.glane(n, i, size, false), Mu = i => self.glane(m, i, size, false), Du = i => self.glane(d, i, size, false);
    switch (B) {
      case 0: return map(size, cnt, i => bit4 ? (U ? satU(N_(i) + M_(i), size) : satS(N_(i) + M_(i), size)) : (N_(i) + M_(i)) >> 1n);
      case 1:
        if (!bit4) return map(size, cnt, i => (N_(i) + M_(i) + 1n) >> 1n);
        {
          const op = (w >> 20) & 3, out = [];
          for (let k = 0; k < 2 * regs; k++) {
            const a = U32[2 * n + k], b = U32[2 * m + k], dv = U32[2 * d + k];
            out.push(!U ? (op === 0 ? a & b : op === 1 ? a & ~b : op === 2 ? a | b : a | ~b)
              : (op === 0 ? a ^ b : op === 1 ? (dv & a) | (~dv & b) : op === 2 ? (a & b) | (dv & ~b) : (dv & b) | (a & ~b)));
          }
          for (let k = 0; k < 2 * regs; k++) U32[2 * d + k] = out[k];
          return;
        }
      case 2: return map(size, cnt, i => bit4 ? (U ? satU(N_(i) - M_(i), size) : satS(N_(i) - M_(i), size)) : (N_(i) - M_(i)) >> 1n);
      case 3: return map(size, cnt, i => (bit4 ? N_(i) >= M_(i) : N_(i) > M_(i)) ? -1n : 0n);
      case 4: case 5: return map(size, cnt, i => {
        const sh = Number(BigInt.asIntN(8, self.glane(n, i, size, false) & 255n));
        const v = M_(i); let res;
        if (sh >= 0) res = sh >= size + 1 ? (v === 0n ? 0n : (v << 70n)) : v << BigInt(sh);
        else { const s = BigInt(Math.min(-sh, size + 1)); res = B === 5 ? (v + (1n << (s - 1n))) >> s : v >> s; }
        if (bit4) return U ? satU(res, size) : satS(res, size);
        return res;
      });
      case 6: return map(size, cnt, i => { const a = N_(i), b = M_(i); return bit4 ? (a < b ? a : b) : (a > b ? a : b); });
      case 7: return map(size, cnt, i => { const a = N_(i), b = M_(i), ad = a > b ? a - b : b - a; return bit4 ? Du(i) + ad : ad; });
      case 8: return map(size, cnt, i => bit4 ? (U ? (Nu(i) === Mu(i) ? -1n : 0n) : ((Nu(i) & Mu(i)) ? -1n : 0n)) : (U ? Nu(i) - Mu(i) : Nu(i) + Mu(i)));
      case 9:
        if (!bit4) return map(size, cnt, i => U ? Du(i) - Nu(i) * Mu(i) : Du(i) + Nu(i) * Mu(i));
        if (!U) return map(size, cnt, i => Nu(i) * Mu(i));
        if (size === 8) return map(8, cnt, i => { let a = Number(Nu(i)), b = Number(Mu(i)), r = 0; for (let k = 0; k < 8; k++) if ((b >> k) & 1) r ^= a << k; return BigInt(r & 255); });
        break;
      case 10: {
        const half = 64 / size / 2, out = [];
        for (let i = 0; i < half; i++) { const a = self.lane(n, 2 * i, size, !U), b = self.lane(n, 2 * i + 1, size, !U); out.push(bit4 ? (a < b ? a : b) : (a > b ? a : b)); }
        for (let i = 0; i < half; i++) { const a = self.lane(m, 2 * i, size, !U), b = self.lane(m, 2 * i + 1, size, !U); out.push(bit4 ? (a < b ? a : b) : (a > b ? a : b)); }
        out.forEach((v, i) => self.setLane(d, i, size, v)); return;
      }
      case 11:
        if (bit4 && !U) {
          const half = 64 / size / 2, out = [];
          for (let i = 0; i < half; i++) out.push(self.lane(n, 2 * i, size, false) + self.lane(n, 2 * i + 1, size, false));
          for (let i = 0; i < half; i++) out.push(self.lane(m, 2 * i, size, false) + self.lane(m, 2 * i + 1, size, false));
          out.forEach((v, i) => self.setLane(d, i, size, v)); return;
        }
        if (!bit4 && (size === 16 || size === 32)) {   // VQDMULH / VQRDMULH
          return map(size, cnt, i => { let p = 2n * self.glane(n, i, size, true) * self.glane(m, i, size, true); if (U) p += 1n << BigInt(size - 1); return satS(p >> BigInt(size), size); });
        }
        break;
      case 13: {
        const c2 = 2 * regs;
        if (!bit4 && !U) return fmap(c2, (a, b) => sz ? a - b : a + b);
        if (!bit4 && U && !sz) { const r0 = fr(fnz(F32[2 * n]) + fnz(F32[2 * n + 1])), r1 = fr(fnz(F32[2 * m]) + fnz(F32[2 * m + 1])); F32[2 * d] = fnz(r0); F32[2 * d + 1] = fnz(r1); if (r0 !== r0) U32[2 * d] = 0x7fc00000; if (r1 !== r1) U32[2 * d + 1] = 0x7fc00000; return; }
        if (!bit4 && U && sz) return fmap(c2, (a, b) => Math.abs(fr(a - b)));
        if (bit4 && !U) return fmap(c2, (a, b, c) => sz ? c - fnz(fr(a * b)) : c + fnz(fr(a * b)));
        if (bit4 && U && !sz) return fmap(c2, (a, b) => a * b);
        break;
      }
      case 14: {
        const c2 = 2 * regs;
        if (!bit4 && !U && !sz) return fmap(c2, (a, b) => mask(a === b));
        if (!bit4 && U) return fmap(c2, (a, b) => mask(sz ? a > b : a >= b));
        if (bit4 && U) return fmap(c2, (a, b) => mask(sz ? Math.abs(a) > Math.abs(b) : Math.abs(a) >= Math.abs(b)));
        break;
      }
      case 15: {
        const c2 = 2 * regs;
        const mm = (a, b) => (a !== a || b !== b) ? NaN : sz ? (a < b ? a : b === a ? (Object.is(a, -0) ? a : b) : b) : (a > b ? a : b === a ? (Object.is(a, 0) ? a : b) : b);
        if (!bit4 && !U) return fmap(c2, mm);
        if (!bit4 && U) {
          const r0 = mm(fnz(F32[2 * n]), fnz(F32[2 * n + 1])), r1 = mm(fnz(F32[2 * m]), fnz(F32[2 * m + 1]));
          [r0, r1].forEach((v, i) => { if (v !== v) U32[2 * d + i] = 0x7fc00000; else F32[2 * d + i] = v; }); return;
        }
        if (bit4 && !U) return fmap(c2, (a, b) => sz ? (3 - fr(a * b)) / 2 : 2 - fr(a * b));
        break;
      }
    }
    throw undef(w);
  }
  if ((A & 0x17) === 0x10 && (Cb & 9) === 1) {
    /* ---------------- one register and a modified immediate */
    const cmode = B, op = (w >> 5) & 1, imm8 = (U << 7) | ((w >> 12) & 0x70) | (w & 15);
    let lo = 0, hi = 0;
    const rep = v => { lo = v | 0; hi = v | 0; };
    switch (cmode >> 1) {
      case 0: rep(imm8); break; case 1: rep(imm8 << 8); break; case 2: rep(imm8 << 16); break; case 3: rep(imm8 << 24); break;
      case 4: rep(imm8 | (imm8 << 16)); break; case 5: rep((imm8 << 8) | (imm8 << 24)); break;
      case 6: rep((cmode & 1) ? (imm8 << 16) | 0xffff : (imm8 << 8) | 0xff); break;
      default:
        if (!(cmode & 1) && !op) rep(imm8 * 0x01010101);
        else if (!(cmode & 1) && op) { const b = []; for (let i = 0; i < 8; i++) b.push((imm8 >> i) & 1 ? 255 : 0); lo = b[0] | b[1] << 8 | b[2] << 16 | b[3] << 24; hi = b[4] | b[5] << 8 | b[6] << 16 | b[7] << 24; }
        else if ((cmode & 1) && !op) rep(((imm8 & 0x80) << 24) | ((imm8 & 0x40) ? 0x3e000000 : 0x40000000) | ((imm8 & 0x3f) << 19));
        else throw undef(w);
    }
    const orrbic = cmode < 12 && (cmode & 1);
    for (let k = 0; k < regs; k++) {
      const dd = d + k;
      if (orrbic) { if (op) { U32[2 * dd] &= ~lo; U32[2 * dd + 1] &= ~hi; } else { U32[2 * dd] |= lo; U32[2 * dd + 1] |= hi; } }
      else if (op && cmode !== 14) { U32[2 * dd] = ~lo; U32[2 * dd + 1] = ~hi; }
      else { U32[2 * dd] = lo; U32[2 * dd + 1] = hi; }
    }
    return;
  }
  if (Cb & 1) {
    /* ---------------- two registers and a shift amount */
    const L = (w >> 7) & 1, imm6 = (w >> 16) & 63;
    let size;
    if (L) size = 64; else if (imm6 & 32) size = 32; else if (imm6 & 16) size = 16; else size = 8;
    const cnt = (64 / size) * regs;
    const rsh = BigInt(L ? 64 - imm6 : 2 * size - imm6), lsh = BigInt(L ? imm6 : imm6 - size);
    const Ms = i => self.glane(m, i, size, !U), Mu = i => self.glane(m, i, size, false), Du = i => self.glane(d, i, size, false);
    const rnd = v => (v + (1n << (rsh - 1n))) >> rsh;
    switch (B) {
      case 0: return map(size, cnt, i => Ms(i) >> rsh);
      case 1: return map(size, cnt, i => Du(i) + (Ms(i) >> rsh));
      case 2: return map(size, cnt, i => rnd(Ms(i)));
      case 3: return map(size, cnt, i => Du(i) + rnd(Ms(i)));
      case 4: if (U) { const mk = BigInt.asUintN(size, (1n << BigInt(size)) - 1n) >> rsh; return map(size, cnt, i => (Du(i) & ~mk) | (Mu(i) >> rsh)); } break;
      case 5:
        if (!U) return map(size, cnt, i => Mu(i) << lsh);
        { const mk = (1n << lsh) - 1n; return map(size, cnt, i => (Du(i) & mk) | (Mu(i) << lsh)); }
      case 6: if (U) return map(size, cnt, i => satU(self.glane(m, i, size, true) << lsh, size)); break;           // VQSHLU
      case 7: return map(size, cnt, i => U ? satU(Mu(i) << lsh, size) : satS(self.glane(m, i, size, true) << lsh, size));  // VQSHL
      case 8: case 9: {                                  // narrowing: size is the destination element size
        if (L) break;
        const src = 2 * size, ne = 64 / size, rs = BigInt(2 * size - imm6 + 0) ;
        const shamt = BigInt(src - (imm6 & (size * 2 - 1))) ;
        const sh = BigInt(2 * size) - BigInt(imm6) + 0n;   // = rsh
        const out = [];
        for (let i = 0; i < ne; i++) {
          let v;
          if (B === 8 && !U) v = self.glane(m, i, src, false);
          else if (B === 8 && U) v = self.glane(m, i, src, true);
          else v = self.glane(m, i, src, !U);
          v = Q ? (v + (1n << (rsh - 1n))) >> rsh : v >> rsh;
          if (B === 8 && !U) out.push(v);
          else if (B === 8 && U) out.push(satU(v, size));
          else out.push(U ? satU(v, size) : satS(v, size));
        }
        out.forEach((v, i) => self.setLane(d, i, size, v)); return;
      }
      case 10: if (!L && !Q) {                           // VSHLL / VMOVL
        const ne = 64 / size, out = [];
        for (let i = 0; i < ne; i++) out.push(self.lane(m, i, size, !U) << lsh);
        out.forEach((v, i) => self.gset(d, i, 2 * size, v)); return;
      } break;
      case 14: case 15: {                                // VCVT fixed <-> float
        if (size !== 32 && !L) {}
        const fb = 64 - imm6, toFixed = B === 15, c2 = 2 * regs;
        for (let i = 0; i < c2; i++) {
          if (toFixed) { const x = fnz(F32[2 * m + i]) * Math.pow(2, fb); U32[2 * d + i] = f2int(x, !!U, 0); }
          else { const v = U ? U32[2 * m + i] >>> 0 : U32[2 * m + i] | 0; const f = fr(v / Math.pow(2, fb)); F32[2 * d + i] = fnz(f); }
        }
        return;
      }
    }
    throw undef(w);
  }
  const sizeb = (w >> 20) & 3;
  if (sizeb !== 3 && !(Cb & 4) && !(Cb & 1)) {
    /* ---------------- three registers of different lengths */
    const size = 8 << sizeb, ne = 64 / size, src2 = 2 * size;
    const Nw = (B === 1 || B === 3), out = [];
    if (B === 4 || B === 6) {                             // VADDHN / VRADDHN / VSUBHN / VRSUBHN
      for (let i = 0; i < ne; i++) {
        let v = B === 4 ? self.glane(n, i, src2, false) + self.glane(m, i, src2, false) : self.glane(n, i, src2, false) - self.glane(m, i, src2, false);
        if (U) v += 1n << BigInt(size - 1);
        out.push(BigInt.asUintN(src2, v) >> BigInt(size));
      }
      out.forEach((v, i) => self.setLane(d, i, size, v)); return;
    }
    for (let i = 0; i < ne; i++) {
      const a = Nw ? self.glane(n, i, src2, !U) : self.lane(n, i, size, !U);
      const b = self.lane(m, i, size, !U);
      const acc = self.glane(d, i, src2, false);
      let v;
      switch (B) {
        case 0: case 1: v = a + b; break;
        case 2: case 3: v = a - b; break;
        case 5: v = acc + (a > b ? a - b : b - a); break;
        case 7: v = a > b ? a - b : b - a; break;
        case 8: v = acc + a * b; break;
        case 10: v = acc - a * b; break;
        case 12: v = a * b; break;
        case 14: if (size === 8 && !U) { let x = Number(self.lane(n, i, 8, false)), y = Number(self.lane(m, i, 8, false)), r = 0; for (let k = 0; k < 8; k++) if ((y >> k) & 1) r ^= x << k; v = BigInt(r); break; }
          throw undef(w);
        case 9: case 11: case 13: {
          if (U || size === 8) throw undef(w);
          const p = 2n * self.lane(n, i, size, true) * self.lane(m, i, size, true);
          const pa = satS(p, src2);
          v = B === 13 ? pa : B === 9 ? satS(self.glane(d, i, src2, true) + pa, src2) : satS(self.glane(d, i, src2, true) - pa, src2);
          break;
        }
        default: throw undef(w);
      }
      out.push(v);
    }
    out.forEach((v, i) => self.gset(d, i, src2, v)); return;
  }
  if (sizeb !== 3 && (Cb & 4) && !(Cb & 1)) {
    /* ---------------- two registers and a scalar */
    const size = 8 << sizeb;
    const mm = size === 16 ? (w & 7) : (w & 15), idx = size === 16 ? ((M << 1) | ((w >> 3) & 1)) : M;
    const fl = B & 1;
    if (fl) {
      if (size !== 32 || ![1, 5, 9].includes(B)) throw undef(w);
      const sc = fnz(F32[2 * mm + idx]), c2 = U ? 4 : 2, out = [];
      for (let i = 0; i < c2; i++) { const a = fnz(F32[2 * n + i]), c = fnz(F32[2 * d + i]), p = fnz(fr(a * sc)); out.push(B === 1 ? fr(c + p) : B === 5 ? fr(c - p) : p); }
      out.forEach((v, i) => { if (v !== v) U32[2 * d + i] = 0x7fc00000; else F32[2 * d + i] = fnz(v); }); return;
    }
    const sc = self.lane(mm, idx, size, false), scs = self.lane(mm, idx, size, true), ne = 64 / size;
    if (B === 0 || B === 4 || B === 8) {
      const cnt = ne * (U ? 2 : 1);
      return map(size, cnt, i => { const p = self.glane(n, i, size, false) * sc; return B === 8 ? p : B === 0 ? self.glane(d, i, size, false) + p : self.glane(d, i, size, false) - p; });
    }
    if (B === 2 || B === 6 || B === 10) {
      const out = [];
      for (let i = 0; i < ne; i++) { const p = self.lane(n, i, size, !U) * (U ? sc : scs); const acc = self.glane(d, i, 2 * size, false); out.push(B === 10 ? p : B === 2 ? acc + p : acc - p); }
      out.forEach((v, i) => self.gset(d, i, 2 * size, v)); return;
    }
    if (B === 12 || B === 13) {
      const cnt = ne * (U ? 2 : 1);
      return map(size, cnt, i => { let p = 2n * self.glane(n, i, size, true) * scs; if (B === 13) p += 1n << BigInt(size - 1); return satS(p >> BigInt(size), size); });
    }
    throw undef(w);
  }
  /* ---------------- A = 1x11x : VEXT, two registers misc, VTBL/VTBX, VDUP scalar */
  if (!U) {
    if (Cb & 1) throw undef(w);
    const imm4 = B, bytes = 8 * regs, src = [];
    for (let i = 0; i < bytes; i++) src.push(this.vU8[8 * n + i]);
    for (let i = 0; i < bytes; i++) src.push(this.vU8[8 * m + i]);
    for (let i = 0; i < bytes; i++) this.vU8[8 * d + i] = src[imm4 + i];
    return;
  }
  if ((B & 0xc) === 0x8) {                               // VTBL / VTBX
    const len = (B & 3) + 1, tbx = (w >> 6) & 1, table = [];
    for (let k = 0; k < len; k++) for (let i = 0; i < 8; i++) table.push(this.vU8[8 * ((n + k) & 31) + i]);
    const out = [];
    for (let i = 0; i < 8; i++) { const ix = this.vU8[8 * m + i]; out.push(ix < 8 * len ? table[ix] : (tbx ? this.vU8[8 * d + i] : 0)); }
    for (let i = 0; i < 8; i++) this.vU8[8 * d + i] = out[i];
    return;
  }
  if (B === 12 && !(Cb & 8)) {                           // VDUP (scalar)
    const imm4 = (w >> 16) & 15; let size, idx;
    if (imm4 & 1) { size = 8; idx = imm4 >> 1; } else if (imm4 & 2) { size = 16; idx = imm4 >> 2; } else { size = 32; idx = imm4 >> 3; }
    const v = this.lane(m, idx, size, false);
    for (let k = 0; k < regs; k++) for (let i = 0; i < 64 / size; i++) this.setLane(d + k, i, size, v);
    return;
  }
  if (B & 8) throw undef(w);
  {
    /* two registers, miscellaneous: A2 = bits 17:16, B5 = bits 10:6 */
    const A2 = (w >> 16) & 3, B5 = (w >> 6) & 31, size = 8 << ((w >> 18) & 3), ne = 64 / size, cnt = ne * regs;
    const Mu = i => self.glane(m, i, size, false), Ms = i => self.glane(m, i, size, true);
    if (A2 === 0) {
      if (B5 < 6) { const grp = [64, 32, 16][B5 >> 1], per = grp / size; if (per < 1) throw undef(w); return map(size, cnt, i => Mu(i - (i % per) + (per - 1 - (i % per)))); }
      if ((B5 & 0x1c) === 0x08 || (B5 & 0x1c) === 0x18) {   // VPADDL / VPADAL
        const uns = (B5 >> 1) & 1, acc = (B5 & 0x10) !== 0, out = [];
        for (let i = 0; i < cnt / 2; i++) { let v = self.glane(m, 2 * i, size, !uns) + self.glane(m, 2 * i + 1, size, !uns); if (acc) v += self.glane(d, i, 2 * size, false); out.push(v); }
        out.forEach((v, i) => self.gset(d, i, 2 * size, v)); return;
      }
      if ((B5 & 0x1e) === 0x10) return map(size, cnt, i => { const v = Ms(i), x = v < 0n ? ~v : v; let c = 0; for (let b = size - 2; b >= 0 && !((x >> BigInt(b)) & 1n); b--) c++; return BigInt(c); });   // VCLS
      if ((B5 & 0x1e) === 0x12) return map(size, cnt, i => { const v = Mu(i); let c = 0; for (let b = size - 1; b >= 0 && !((v >> BigInt(b)) & 1n); b--) c++; return BigInt(c); });          // VCLZ
      if ((B5 & 0x1e) === 0x14) { for (let i = 0; i < 8 * regs; i++) { let x = this.vU8[8 * m + i], c = 0; while (x) { c += x & 1; x >>= 1; } this.vU8[8 * d + i] = c; } return; }                       // VCNT
      if ((B5 & 0x1e) === 0x16) { for (let k = 0; k < 2 * regs; k++) U32[2 * d + k] = ~U32[2 * m + k]; return; }                                                                                 // VMVN
      if ((B5 & 0x1e) === 0x1c) return map(size, cnt, i => satS(Ms(i) < 0n ? -Ms(i) : Ms(i), size));    // VQABS
      if ((B5 & 0x1e) === 0x1e) return map(size, cnt, i => satS(-Ms(i), size));                           // VQNEG
    }
    if (A2 === 1) {
      const F = (B5 >> 4) & 1, op = (B5 >> 1) & 7;
      if (!F) {
        switch (op) {
          case 0: return map(size, cnt, i => Ms(i) > 0n ? -1n : 0n);
          case 1: return map(size, cnt, i => Ms(i) >= 0n ? -1n : 0n);
          case 2: return map(size, cnt, i => Ms(i) === 0n ? -1n : 0n);
          case 3: return map(size, cnt, i => Ms(i) <= 0n ? -1n : 0n);
          case 4: return map(size, cnt, i => Ms(i) < 0n ? -1n : 0n);
          case 6: return map(size, cnt, i => Ms(i) < 0n ? -Ms(i) : Ms(i));
          case 7: return map(size, cnt, i => -Ms(i));
        }
      } else if (size === 32) {
        const c2 = 2 * regs, out = [];
        for (let i = 0; i < c2; i++) {
          const x = fnz(F32[2 * m + i]), bits = U32[2 * m + i];
          switch (op) {
            case 0: out.push({ bits: x > 0 ? -1 : 0 }); break; case 1: out.push({ bits: x >= 0 ? -1 : 0 }); break;
            case 2: out.push({ bits: x === 0 ? -1 : 0 }); break; case 3: out.push({ bits: x <= 0 ? -1 : 0 }); break;
            case 4: out.push({ bits: x < 0 ? -1 : 0 }); break;
            case 6: out.push({ bits: bits & 0x7fffffff }); break; case 7: out.push({ bits: bits ^ 0x80000000 }); break;
            default: throw undef(w);
          }
        }
        out.forEach((v, i) => { U32[2 * d + i] = v.bits; }); return;
      }
    }
    if (A2 === 2) {
      if ((B5 & 0x1e) === 0) { for (let k = 0; k < 2 * regs; k++) { const t = U32[2 * d + k]; U32[2 * d + k] = U32[2 * m + k]; U32[2 * m + k] = t; } return; }   // VSWP
      if ((B5 & 0x1e) === 2) {                                                                                                                                 // VTRN
        const out = [];
        for (let i = 0; i < cnt; i += 2) { out.push([d, i + 1, self.glane(m, i, size, false)], [m, i, self.glane(d, i + 1, size, false)]); }
        for (const [rr, i, v] of out) self.gset(rr, i, size, v); return;
      }
      if ((B5 & 0x1c) === 4) {                                                                                                                                 // VUZP / VZIP
        const zip = (B5 >> 1) & 1, a = [], b = [];
        for (let i = 0; i < cnt; i++) { a.push(self.glane(d, i, size, false)); b.push(self.glane(m, i, size, false)); }
        let x, y;
        if (zip) { const all = []; for (let i = 0; i < cnt; i++) all.push(a[i], b[i]); x = all.slice(0, cnt); y = all.slice(cnt); }
        else { const all = a.concat(b); x = all.filter((_, i) => !(i & 1)); y = all.filter((_, i) => i & 1); }
        for (let i = 0; i < cnt; i++) { self.gset(d, i, size, x[i]); self.gset(m, i, size, y[i]); }
        return;
      }
      if ((B5 & 0x1c) === 8) {                                                                                                                                 // VMOVN / VQMOVUN / VQMOVN
        const k = B5 & 3, out = [];
        for (let i = 0; i < ne; i++) {
          const s = self.glane(m, i, 2 * size, k === 2), u = self.glane(m, i, 2 * size, false), ss = self.glane(m, i, 2 * size, true);
          out.push(k === 0 ? u : k === 1 ? satU(ss, size) : k === 2 ? satS(ss, size) : satU(u, size));
        }
        out.forEach((v, i) => self.setLane(d, i, size, v)); return;
      }
      if (B5 === 0x0c) {                                                                                                                                       // VSHLL (max)
        const out = []; for (let i = 0; i < ne; i++) out.push(self.lane(m, i, size, false) << BigInt(size));
        out.forEach((v, i) => self.gset(d, i, 2 * size, v)); return;
      }
    }
    if (A2 === 3 && (B5 & 0x18) === 0x18 && size === 32) {                                                                                                     // VCVT f32 <-> s32/u32
      const op2 = (B5 >> 1) & 3, c2 = 2 * regs, out = [];
      for (let i = 0; i < c2; i++) {
        const j = 2 * m + i;
        switch (op2) {
          case 0: out.push({ f: fnz(fr(this.vI32[j])) }); break;
          case 1: out.push({ f: fnz(fr(U32[j] >>> 0)) }); break;
          case 2: out.push({ b: f2int(fnz(F32[j]), false, 0) }); break;
          default: out.push({ b: f2int(fnz(F32[j]), true, 0) });
        }
      }
      out.forEach((v, i) => { if ('f' in v) F32[2 * d + i] = v.f; else U32[2 * d + i] = v.b; }); return;
    }
  }
  throw undef(w);
};
function flushZ(x) { return (x !== 0 && Math.abs(x) < 1.1754943508222875e-38) ? (x < 0 ? -0 : 0) : x; }

})();
