/* Block translator ("JIT") for the Thumb code of the ARM interpreter in armvm.js.
   A run of straight-line Thumb instructions is turned into one JavaScript function that does exactly what the
   interpreter does for those instructions, so the JavaScript engine can compile it to machine code.
   - A block starts at an address the interpreter has reached JIT_HOT times, outside an IT block, in Thumb state.
   - A block ends after a branch / call / return, or before any instruction this file does not translate (the
     interpreter then runs that instruction). Instructions are never partly translated.
   - The block function returns the next pc with the Thumb bit; vm.jk = 1 where the interpreter would re-check the
     target (calls, returns, BX: stubs, HLE, PLT); vm.jn = number of instructions executed.
   - When the PLT bypass rewrites a call site inside a block, that block is dropped and translated again later. */
'use strict';

function installJIT(vm, opts = {}) {
  const HOT = opts.hot || 3000;
  const end = Math.min(vm.imageEnd >>> 0, vm.memSize) >>> 0;
  const t = new Int32Array((end >>> 1) + 2);   // >0: block index, 0..-HOT+1: heat, -HOT: compile now, -HOT-1: never
  const fns = [null], blocks = [null];
  const stats = { blocks: 0, failed: 0, dropped: 0, instr: 0 };
  const m8 = vm.m8, m16 = vm.m16, m32 = vm.m32, mi8 = vm.mi8, mi16 = vm.mi16, r = vm.r, hleAt = vm.hleAt;
  const rd32 = a => (a & 3) ? (m8[a] | m8[a + 1] << 8 | m8[a + 2] << 16 | m8[a + 3] << 24) : m32[a >> 2];
  const wr32 = (a, v) => { if (a & 3) { m8[a] = v; m8[a + 1] = v >> 8; m8[a + 2] = v >> 16; m8[a + 3] = v >> 24; } else m32[a >> 2] = v; };
  const rdu16 = a => (a & 1) ? (m8[a] | m8[a + 1] << 8) : m16[a >> 1];
  const rds16 = a => (a & 1) ? ((m8[a] | m8[a + 1] << 8) << 16 >> 16) : mi16[a >> 1];
  const wr16 = (a, v) => { if (a & 1) { m8[a] = v; m8[a + 1] = v >> 8; } else m16[a >> 1] = v; };
  const CND = ['Z', '!Z', 'C', '!C', 'N', '!N', 'V', '!V', '(C && !Z)', '(!C || Z)', '(N === V)', '(N !== V)', '(!Z && N === V)', '(Z || N !== V)'];
  const h = x => '0x' + (x >>> 0).toString(16);
  const NZ = 'N = res >>> 31; Z = res === 0 ? 1 : 0;';
  const DEPTH = opts.depth || 160;
  // call a translated function directly (no trip through the interpreter); falls back to a normal exit otherwise
  const nestCall = (tgExpr, nxt) => `if (vm.jd < ${DEPTH} && ${tgExpr} < ${end} && !hleAt[${tgExpr} >> 1]) { const j = JT[${tgExpr} >> 1]; if (j > 0) { vm.N = N; vm.Z = Z; vm.C = C; vm.V = V; vm.jd++; const nx = FN[j](${tgExpr}); vm.jd--; N = vm.N; Z = vm.Z; C = vm.C; V = vm.V; cnt += vm.jn; if (nx === ${(nxt | 1) >>> 0} && !hleAt[${nxt >> 1}]) { pc = ${nxt}; continue; } return XF(N, Z, C, V, cnt, nx, vm.jk); } }`;


  // Translate one instruction at cur. Returns { code, len, exit } where exit is null (falls through), or
  // { code } that ends the block (it must "return"), or null when the instruction is not translated.
  function one(cur) {
    const op = m16[cur >> 1];
    const PC = (cur + 4) | 0, nxt = (cur + 2) >>> 0;
    const ret = (pcExpr, chk) => `return X(${pcExpr}, ${chk});`;
    switch (op >> 11) {
      case 0: { const rd = op & 7, sh = (op >> 6) & 31, rm = (op >> 3) & 7;
        return { len: 2, code: sh ? `{ let v = r[${rm}]; C = (v >>> ${32 - sh}) & 1; v = v << ${sh}; r[${rd}] = v; N = v >>> 31; Z = v === 0 ? 1 : 0; }`
                                  : `{ const v = r[${rm}]; r[${rd}] = v; N = v >>> 31; Z = v === 0 ? 1 : 0; }` }; }
      case 1: { const rd = op & 7, sh = (op >> 6) & 31, rm = (op >> 3) & 7;
        return { len: 2, code: sh ? `{ let v = r[${rm}]; C = (v >>> ${sh - 1}) & 1; v = v >>> ${sh}; r[${rd}] = v; N = v >>> 31; Z = v === 0 ? 1 : 0; }`
                                  : `{ const v = r[${rm}]; C = v >>> 31; r[${rd}] = 0; N = 0; Z = 1; }` }; }
      case 2: { const rd = op & 7, sh = (op >> 6) & 31, rm = (op >> 3) & 7;
        return { len: 2, code: sh ? `{ let v = r[${rm}]; C = (v >> ${sh - 1}) & 1; v = v >> ${sh}; r[${rd}] = v; N = v >>> 31; Z = v === 0 ? 1 : 0; }`
                                  : `{ let v = r[${rm}]; C = v >>> 31; v = v >> 31; r[${rd}] = v; N = v >>> 31; Z = v === 0 ? 1 : 0; }` }; }
      case 3: { const rd = op & 7, a = `r[${(op >> 3) & 7}]`, b = (op & 0x400) ? `${(op >> 6) & 7}` : `r[${(op >> 6) & 7}]`;
        return { len: 2, code: (op & 0x200)
          ? `{ const a = ${a}, b = ${b}, res = (a - b) | 0; C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; r[${rd}] = res; ${NZ} }`
          : `{ const a = ${a}, b = ${b}, res = (a + b) | 0; C = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; r[${rd}] = res; ${NZ} }` }; }
      case 4: { const v = op & 255; return { len: 2, code: `r[${(op >> 8) & 7}] = ${v}; N = 0; Z = ${v === 0 ? 1 : 0};` }; }
      case 5: { const b = op & 255; return { len: 2, code: `{ const a = r[${(op >> 8) & 7}], res = (a - ${b}) | 0; C = (a >>> 0) >= ${b} ? 1 : 0; V = ((a ^ ${b}) & (a ^ res)) >>> 31; ${NZ} }` }; }
      case 6: { const rd = (op >> 8) & 7, b = op & 255; return { len: 2, code: `{ const a = r[${rd}], res = (a + ${b}) | 0; C = (a >>> 0) + ${b} > 0xffffffff ? 1 : 0; V = (~(a ^ ${b}) & (a ^ res)) >>> 31; ${NZ} r[${rd}] = res; }` }; }
      case 7: { const rd = (op >> 8) & 7, b = op & 255; return { len: 2, code: `{ const a = r[${rd}], res = (a - ${b}) | 0; C = (a >>> 0) >= ${b} ? 1 : 0; V = ((a ^ ${b}) & (a ^ res)) >>> 31; ${NZ} r[${rd}] = res; }` }; }
      case 8: {
        if (!(op & 0x400)) {
          const rd = op & 7, opc = (op >> 6) & 15;
          const B = [
            `res = a & b; r[rd] = res;`,
            `res = a ^ b; r[rd] = res;`,
            `{ const s = b & 255; res = a; if (s) { if (s < 32) { c = (a >>> (32 - s)) & 1; res = a << s; } else { c = s === 32 ? a & 1 : 0; res = 0; } } r[rd] = res; }`,
            `{ const s = b & 255; res = a; if (s) { if (s < 32) { c = (a >>> (s - 1)) & 1; res = a >>> s; } else { c = s === 32 ? a >>> 31 : 0; res = 0; } } r[rd] = res; }`,
            `{ const s = b & 255; res = a; if (s) { if (s < 32) { c = (a >> (s - 1)) & 1; res = a >> s; } else { c = a >>> 31; res = a >> 31; } } r[rd] = res; }`,
            `{ const t = (a >>> 0) + (b >>> 0) + C; res = t | 0; c = t > 0xffffffff ? 1 : 0; v = (~(a ^ b) & (a ^ res)) >>> 31; r[rd] = res; }`,
            `{ const t = (a >>> 0) - (b >>> 0) - (1 - C); res = t | 0; c = t >= 0 ? 1 : 0; v = ((a ^ b) & (a ^ res)) >>> 31; r[rd] = res; }`,
            `{ const s = b & 255; res = a; if (s) { const k = s & 31; if (k) res = (a >>> k) | (a << (32 - k)); c = res >>> 31; } r[rd] = res; }`,
            `res = a & b;`,
            `res = (0 - b) | 0; c = b === 0 ? 1 : 0; v = (b & res) >>> 31; r[rd] = res;`,
            `res = (a - b) | 0; c = (a >>> 0) >= (b >>> 0) ? 1 : 0; v = ((a ^ b) & (a ^ res)) >>> 31;`,
            `res = (a + b) | 0; c = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; v = (~(a ^ b) & (a ^ res)) >>> 31;`,
            `res = a | b; r[rd] = res;`,
            `res = Math.imul(a, b); r[rd] = res;`,
            `res = a & ~b; r[rd] = res;`,
            `res = ~b; r[rd] = res;`][opc];
          return { len: 2, code: `{ const rd = ${rd}, a = r[rd], b = r[${(op >> 3) & 7}]; let res, c = C, v = V; ${B} ${NZ} C = c; V = v; }` };
        }
        if ((op & 0x300) !== 0x300) {
          const rd = (op & 7) | ((op >> 4) & 8), rm = (op >> 3) & 15;
          const vmx = rm === 15 ? `${PC}` : `r[${rm}]`;
          switch ((op >> 8) & 3) {
            case 0:
              if (rd === 15) return { len: 2, exit: true, code: ret(`((${PC} + ${vmx}) & ~1) >>> 0 | 1`, 1) };
              return { len: 2, code: `r[${rd}] = (r[${rd}] + ${vmx}) | 0;` };
            case 1: { const a = rd === 15 ? `${PC}` : `r[${rd}]`;
              return { len: 2, code: `{ const a = ${a}, b = ${vmx}, res = (a - b) | 0; C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; ${NZ} }` }; }
            default:
              if (rd === 15) return { len: 2, exit: true, code: ret(`(${vmx} & ~1) >>> 0 | 1`, 1) };
              return { len: 2, code: `r[${rd}] = ${vmx};` };
          }
        }
        { // BX / BLX Rm
          const rm = (op >> 3) & 15, tx = rm === 15 ? `${(cur + 4) >>> 0}` : `r[${rm}]`;
          if (op & 0x80) return { len: 2, exit: true, call: nxt, code: `{ const t = ${tx}; r[14] = ${(nxt | 1) >>> 0}; if (t & 1) { const tg = (t & ~1) >>> 0; ${nestCall('tg', nxt)} } return X(T(t), 1); }` };
          return { len: 2, exit: true, code: `{ const t = ${tx}; return X(T(t), 1); }` };
        }
      }
      case 9: return { len: 2, code: `r[${(op >> 8) & 7}] = m32[${(((cur + 4) & ~3) + ((op & 255) << 2)) >> 2}];` };
      case 10: case 11: {
        const rd = op & 7, a = `(r[${(op >> 3) & 7}] + r[${(op >> 6) & 7}]) >>> 0`;
        const L = [`wr32(${a}, r[${rd}]);`, `wr16(${a}, r[${rd}]);`, `m8[${a}] = r[${rd}];`, `r[${rd}] = mi8[${a}];`,
                   `r[${rd}] = rd32(${a});`, `r[${rd}] = rdu16(${a});`, `r[${rd}] = m8[${a}];`, `r[${rd}] = rds16(${a});`][(op >> 9) & 7];
        return { len: 2, code: L };
      }
      case 12: return { len: 2, code: `wr32((r[${(op >> 3) & 7}] + ${((op >> 6) & 31) * 4}) >>> 0, r[${op & 7}]);` };
      case 13: return { len: 2, code: `r[${op & 7}] = rd32((r[${(op >> 3) & 7}] + ${((op >> 6) & 31) * 4}) >>> 0);` };
      case 14: return { len: 2, code: `m8[(r[${(op >> 3) & 7}] + ${(op >> 6) & 31}) >>> 0] = r[${op & 7}];` };
      case 15: return { len: 2, code: `r[${op & 7}] = m8[(r[${(op >> 3) & 7}] + ${(op >> 6) & 31}) >>> 0];` };
      case 16: return { len: 2, code: `wr16((r[${(op >> 3) & 7}] + ${((op >> 6) & 31) * 2}) >>> 0, r[${op & 7}]);` };
      case 17: return { len: 2, code: `r[${op & 7}] = rdu16((r[${(op >> 3) & 7}] + ${((op >> 6) & 31) * 2}) >>> 0);` };
      case 18: return { len: 2, code: `wr32((r[13] + ${(op & 255) << 2}) >>> 0, r[${(op >> 8) & 7}]);` };
      case 19: return { len: 2, code: `r[${(op >> 8) & 7}] = rd32((r[13] + ${(op & 255) << 2}) >>> 0);` };
      case 20: return { len: 2, code: `r[${(op >> 8) & 7}] = ${(((cur + 4) & ~3) + ((op & 255) << 2)) | 0};` };
      case 21: return { len: 2, code: `r[${(op >> 8) & 7}] = (r[13] + ${(op & 255) << 2}) | 0;` };
      case 22: case 23: {
        const sub = (op >> 8) & 15;
        switch (sub) {
          case 0: { const v = (op & 127) << 2; return { len: 2, code: (op & 0x80) ? `r[13] = r[13] - ${v};` : `r[13] = r[13] + ${v};` }; }
          case 1: case 3: case 9: case 11: {
            const nz = !!(op & 0x800), tgt = (cur + 4 + (((op >> 3) & 31) << 1) + ((op >> 3) & 0x40)) >>> 0;
            return { len: 2, br: { c: `(r[${op & 7}] === 0) !== ${nz}`, t: tgt, f: nxt } };
          }
          case 2: { const v = `r[${(op >> 3) & 7}]`, rd = op & 7;
            return { len: 2, code: [`r[${rd}] = (${v} << 16) >> 16;`, `r[${rd}] = (${v} << 24) >> 24;`, `r[${rd}] = ${v} & 0xffff;`, `r[${rd}] = ${v} & 255;`][(op >> 6) & 3] }; }
          case 4: case 5: {
            const list = op & 255; let c = `{ let sp = r[13] >>> 0;`;
            if (op & 0x100) c += ` sp -= 4; wr32(sp, r[14]);`;
            for (let i = 7; i >= 0; i--) if (list & (1 << i)) c += ` sp -= 4; wr32(sp, r[${i}]);`;
            return { len: 2, code: c + ` r[13] = sp; }` };
          }
          case 6: if ((op & 0xffe8) === 0xb660 || (op & 0xfff7) === 0xb650) return { len: 2, code: '' }; return null;
          case 10: { const v = `r[${(op >> 3) & 7}]`, rd = op & 7;
            switch ((op >> 6) & 3) {
              case 0: return { len: 2, code: `{ const v = ${v}; r[${rd}] = (v << 24) | ((v << 8) & 0xff0000) | ((v >> 8) & 0xff00) | ((v >>> 24) & 255); }` };
              case 1: return { len: 2, code: `{ const v = ${v}; r[${rd}] = ((v << 8) & 0xff00ff00) | ((v >>> 8) & 0x00ff00ff); }` };
              case 3: return { len: 2, code: `{ const v = ${v}; r[${rd}] = ((((v & 255) << 8) | ((v >> 8) & 255)) << 16) >> 16; }` };
              default: return null;
            } }
          case 12: case 13: {
            const list = op & 255; let c = `{ let sp = r[13] >>> 0;`;
            for (let i = 0; i < 8; i++) if (list & (1 << i)) c += ` r[${i}] = rd32(sp); sp += 4;`;
            if (op & 0x100) return { len: 2, exit: true, code: c + ` const t = rd32(sp); sp += 4; r[13] = sp; return X(T(t), 1); }` };
            return { len: 2, code: c + ` r[13] = sp; }` };
          }
          case 15: if (op & 15) return null; return { len: 2, code: '' };   // IT stays with the interpreter; hints are no-ops
          default: return null;
        }
      }
      case 24: { const rn = (op >> 8) & 7; let c = `{ let a = r[${rn}] >>> 0;`;
        for (let i = 0; i < 8; i++) if (op & (1 << i)) c += ` wr32(a, r[${i}]); a += 4;`;
        return { len: 2, code: c + ` r[${rn}] = a; }` }; }
      case 25: { const rn = (op >> 8) & 7; let c = `{ let a = r[${rn}] >>> 0;`;
        for (let i = 0; i < 8; i++) if (op & (1 << i)) c += ` r[${i}] = rd32(a); a += 4;`;
        return { len: 2, code: c + (!(op & (1 << rn)) ? ` r[${rn}] = a; }` : ` }`) }; }
      case 26: case 27: {
        const cond = (op >> 8) & 15; if (cond >= 14) return null;
        const tgt = (cur + 4 + (((op & 255) << 24) >> 23)) >>> 0;
        return { len: 2, br: { c: CND[cond], t: tgt, f: nxt } };
      }
      case 28: { const tgt = (cur + 4 + (((op & 2047) << 21) >> 20)) >>> 0; return { len: 2, br: { c: null, t: tgt } }; }
      default: return t32(cur, op, m16[(cur + 2) >> 1]);
    }
  }

  const DP = {   // shared data-processing bodies (modified immediate / shifted register): a, b, sc given
    0: `res = a & b;`, 1: `res = a & ~b;`, 4: `res = a ^ b;`,
    8: `logical = false; res = (a + b) | 0; if (S) { C = (a >>> 0) + (b >>> 0) > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; }`,
    10: `{ logical = false; const t = (a >>> 0) + (b >>> 0) + C; res = t | 0; if (S) { C = t > 0xffffffff ? 1 : 0; V = (~(a ^ b) & (a ^ res)) >>> 31; } }`,
    11: `{ logical = false; const t = (a >>> 0) - (b >>> 0) - (1 - C); res = t | 0; if (S) { C = t >= 0 ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; } }`,
    13: `logical = false; res = (a - b) | 0; if (S) { C = (a >>> 0) >= (b >>> 0) ? 1 : 0; V = ((a ^ b) & (a ^ res)) >>> 31; }`,
    14: `logical = false; res = (b - a) | 0; if (S) { C = (b >>> 0) >= (a >>> 0) ? 1 : 0; V = ((b ^ a) & (b ^ res)) >>> 31; }`,
  };
  function dpBody(opc, S, rn, rd, aExpr, bDecl, extra) {
    let body;
    if (opc === 2) body = rn === 15 ? `res = b;` : `res = a | b;`;
    else if (opc === 3) body = rn === 15 ? `res = ~b;` : `res = a | ~b;`;
    else if (extra && extra[opc]) body = extra[opc];
    else if (DP[opc] !== undefined) body = DP[opc];
    else return null;
    const write = !((opc === 0 || opc === 4 || opc === 8 || opc === 13) && rd === 15);
    if (rd === 15 && write) return null;          // a pc write would be a branch: leave it to the interpreter
    if (rd === 13 || rn === 13) { /* plain register use, same as the interpreter */ }
    return `{ const S = ${S}, a = ${aExpr}; ${bDecl} let res, logical = true; ${body} ${S ? `if (${opc === 6 ? 'false' : 'true'}) { N = res >>> 31; Z = res === 0 ? 1 : 0; if (logical) C = sc; }` : ''} ${write ? `r[${rd}] = res;` : ''} }`;
  }

  function t32(cur, hw1, hw2) {
    const PCv = (cur + 4) | 0, nxt = (cur + 4) >>> 0;
    const g1 = (hw1 >> 11) & 3;
    if (g1 === 2) {
      if (hw2 & 0x8000) {
        const k = hw2 & 0x5000;
        if (k === 0x5000 || k === 0x4000 || k === 0x1000) {
          const S = (hw1 >> 10) & 1, I1 = 1 ^ ((hw2 >> 13) & 1) ^ S, I2 = 1 ^ ((hw2 >> 11) & 1) ^ S;
          const off = ((((S << 24) | (I1 << 23) | (I2 << 22) | ((hw1 & 0x3ff) << 12) | ((hw2 & 0x7ff) << 1)) << 7) >> 7);
          if (k === 0x1000) return { len: 4, br: { c: null, t: (PCv + off) >>> 0 } };
          if (k === 0x5000) { const tg = (PCv + off) >>> 0; if (tg < end && hleAt[tg >> 1] === 2)   // call through a PLT stub: resolve (and patch the call site) like the interpreter
            return { len: 4, exit: true, call: nxt, code: `r[14] = ${(nxt | 1) >>> 0}; { const t2 = vm.pltTarget(${tg}, ${(nxt | 1) >>> 0}) >>> 0; if (t2 & 1) { const tg = (t2 & ~1) >>> 0; ${nestCall('tg', nxt)} } return X(T(t2), 1); }` };
          return { len: 4, exit: true, call: nxt, code: `r[14] = ${(nxt | 1) >>> 0}; ${tg < end ? nestCall(String(tg), nxt) : ''} return X(${tg | 1}, hleAt[${tg >> 1}] ? 1 : 0);` }; }
          return { len: 4, exit: true, call: nxt, code: `r[14] = ${(nxt | 1) >>> 0}; return X(${((PCv & ~3) + off) >>> 0}, 1);` };
        }
        const cond = (hw1 >> 6) & 15;
        if ((cond & 14) !== 14) {
          const S = (hw1 >> 10) & 1, J1 = (hw2 >> 13) & 1, J2 = (hw2 >> 11) & 1;
          const off = ((((S << 20) | (J2 << 19) | (J1 << 18) | ((hw1 & 0x3f) << 12) | ((hw2 & 0x7ff) << 1)) << 11) >> 11);
          return { len: 4, br: { c: CND[cond], t: (PCv + off) >>> 0, f: nxt } };
        }
        return null;
      }
      if (!(hw1 & 0x200)) {
        const i12 = ((hw1 & 0x400) << 1) | ((hw2 >> 4) & 0x700) | (hw2 & 255);
        let b, sc = 'C';
        if ((i12 & 0xc00) === 0) {
          const v = i12 & 255;
          switch ((i12 >> 8) & 3) { case 0: b = v; break; case 1: b = v | (v << 16); break; case 2: b = (v << 8) | (v << 24); break; default: b = v | (v << 8) | (v << 16) | (v << 24); }
        } else {
          const un = 0x80 | (i12 & 0x7f), rot = i12 >> 7;
          b = (un >>> rot) | (un << (32 - rot)); sc = String(b >>> 31);
        }
        const opc = (hw1 >> 5) & 15, S = (hw1 >> 4) & 1, rn = hw1 & 15, rd = (hw2 >> 8) & 15;
        if (opc === 6 || opc === 5 || opc === 7 || opc === 9 || opc === 12 || opc === 15) return null;
        const code = dpBody(opc, S, rn, rd, rn === 15 ? `${PCv}` : `r[${rn}]`, `const b = ${b | 0}, sc = ${sc};`);
        return code === null ? null : { len: 4, code };
      }
      {
        const pop = (hw1 >> 4) & 31, rn = hw1 & 15, rd = (hw2 >> 8) & 15;
        const imm12 = ((hw1 & 0x400) << 1) | ((hw2 >> 4) & 0x700) | (hw2 & 255);
        if (rd === 15) return null;
        switch (pop) {
          case 0: return { len: 4, code: rn === 15 ? `r[${rd}] = ${((PCv & ~3) + imm12) | 0};` : `r[${rd}] = (r[${rn}] + ${imm12}) | 0;` };
          case 10: return { len: 4, code: rn === 15 ? `r[${rd}] = ${((PCv & ~3) - imm12) | 0};` : `r[${rd}] = (r[${rn}] - ${imm12}) | 0;` };
          case 4: return { len: 4, code: `r[${rd}] = ${((hw1 & 15) << 12) | imm12};` };
          case 12: return { len: 4, code: `r[${rd}] = (r[${rd}] & 0xffff) | ${(((hw1 & 15) << 12) | imm12) << 16};` };
          case 20: case 28: {
            const lsb = ((hw2 >> 10) & 0x1c) | ((hw2 >> 6) & 3), w = (hw2 & 31) + 1;
            const v = `(r[${rn}] >>> ${lsb})`;
            return { len: 4, code: `r[${rd}] = ${pop === 20 ? (w >= 32 ? `${v} | 0` : `((${v} << ${32 - w}) >> ${32 - w})`) : (w >= 32 ? `${v} | 0` : `${v} & ${(1 << w) - 1}`)};` };
          }
          case 22: {
            const lsb = ((hw2 >> 10) & 0x1c) | ((hw2 >> 6) & 3), msb = hw2 & 31;
            if (msb < lsb) return { len: 4, code: '' };
            const w = msb - lsb + 1, mask = (w >= 32 ? -1 : ((1 << w) - 1)) << lsb;
            const src = rn === 15 ? '0' : `(r[${rn}] << ${lsb})`;
            return { len: 4, code: `r[${rd}] = (r[${rd}] & ${~mask}) | (${src} & ${mask});` };
          }
          default: return null;
        }
      }
    }
    if (g1 === 1) {
      const k9 = hw1 & 0x600;
      if (k9 === 0 && !(hw1 & 0x40)) {
        const k = (hw1 >> 7) & 3, L = (hw1 >> 4) & 1, W = (hw1 >> 5) & 1, rn = hw1 & 15, list = hw2;
        if (k !== 1 && k !== 2) return null;
        if (rn === 15 || (!L && (list & 0x8000))) return null;
        let n = 0; for (let i = 0; i < 16; i++) if (list & (1 << i)) n++;
        let c = `{ const base = r[${rn}]; let a = (${k === 1 ? 'base' : `base - ${4 * n}`}) >>> 0; const nb = (${k === 1 ? `base + ${4 * n}` : `base - ${4 * n}`}) | 0;`;
        if (L) {
          const vs = [];
          for (let i = 0; i < 16; i++) if (list & (1 << i)) { c += ` const v${i} = rd32(a); a = (a + 4) >>> 0;`; vs.push(i); }
          if (W) c += ` r[${rn}] = nb;`;
          for (const i of vs) if (i !== 15) c += ` r[${i}] = v${i};`;
          if (list & 0x8000) return { len: 4, exit: true, code: c + ` return X(T(v15), 1); }` };
          return { len: 4, code: c + ` }` };
        }
        for (let i = 0; i < 16; i++) if (list & (1 << i)) c += ` wr32(a, r[${i}]); a = (a + 4) >>> 0;`;
        if (W) c += ` r[${rn}] = nb;`;
        return { len: 4, code: c + ` }` };
      }
      if (k9 === 0) {
        const o1 = (hw1 >> 7) & 3, o2 = (hw1 >> 4) & 3, o3 = (hw2 >> 4) & 15, rn = hw1 & 15;
        if (o1 === 0 && (o2 === 0 || o2 === 1)) return null;
        if (o1 === 1 && o2 === 0) return null;
        if (o1 === 1 && o2 === 1) {
          const rm = hw2 & 15, base = rn === 15 ? `${PCv}` : `r[${rn}]`;
          if (o3 === 0) return { len: 4, exit: true, code: `return X(((${PCv} + 2 * m8[(${base} + r[${rm}]) >>> 0]) >>> 0) | 1, 0);` };
          if (o3 === 1) return { len: 4, exit: true, code: `return X(((${PCv} + 2 * rdu16((${base} + 2 * r[${rm}]) >>> 0)) >>> 0) | 1, 0);` };
          return null;
        }
        const P = (hw1 >> 8) & 1, U = (hw1 >> 7) & 1, W = (hw1 >> 5) & 1, L = (hw1 >> 4) & 1;
        const rt = (hw2 >> 12) & 15, rt2 = (hw2 >> 8) & 15, off = (hw2 & 255) << 2;
        if (rt === 15 || rt2 === 15) return null;
        const base = rn === 15 ? `${PCv & ~3}` : `r[${rn}]`;
        let c = `{ const base = ${base}, nb = (${U ? `base + ${off}` : `base - ${off}`}) | 0, a = (${P ? 'nb' : 'base'}) >>> 0;`;
        if (L) c += ` const x = rd32(a), y = rd32((a + 4) >>> 0); ${W ? `r[${rn}] = nb;` : ''} r[${rt}] = x; r[${rt2}] = y; }`;
        else c += ` wr32(a, r[${rt}]); wr32((a + 4) >>> 0, r[${rt2}]); ${W ? `r[${rn}] = nb;` : ''} }`;
        return { len: 4, code: c };
      }
      if (k9 === 0x200) {
        const opc = (hw1 >> 5) & 15, S = (hw1 >> 4) & 1, rn = hw1 & 15, rd = (hw2 >> 8) & 15, rm = hw2 & 15;
        const typ = (hw2 >> 4) & 3, imm5 = ((hw2 >> 10) & 0x1c) | ((hw2 >> 6) & 3);
        if (rm === 15 || (rn === 15 && opc !== 2 && opc !== 3)) return null;
        let bd;
        switch (typ) {
          case 0: bd = imm5 ? `const v = r[${rm}], sc = (v >>> ${32 - imm5}) & 1, b = v << ${imm5};` : `const b = r[${rm}], sc = C;`; break;
          case 1: bd = imm5 ? `const v = r[${rm}], sc = (v >>> ${imm5 - 1}) & 1, b = v >>> ${imm5};` : `const v = r[${rm}], sc = v >>> 31, b = 0;`; break;
          case 2: bd = imm5 ? `const v = r[${rm}], sc = (v >> ${imm5 - 1}) & 1, b = v >> ${imm5};` : `const v = r[${rm}], sc = v >>> 31, b = v >> 31;`; break;
          default: bd = imm5 ? `const v = r[${rm}], b = (v >>> ${imm5}) | (v << ${32 - imm5}), sc = (v >>> ${imm5 - 1}) & 1;` : `const v = r[${rm}], b = (C << 31) | (v >>> 1), sc = v & 1;`;
        }
        const extra = { 6: (typ & 2) ? `res = (a & 0xffff0000) | (b & 0xffff);` : `res = (a & 0xffff) | (b & 0xffff0000);` };
        const code = dpBody(opc, S, rn, rd, rn === 15 ? '0' : `r[${rn}]`, bd, extra);
        return code === null ? null : { len: 4, code };
      }
      return null;   // coprocessor
    }
    // g1 === 3
    const o2 = (hw1 >> 4) & 0x7f;
    if ((o2 & 0x71) === 0x10 || (o2 & 0x40)) return null;
    if ((o2 & 0x60) === 0) {
      const S = (hw1 >> 8) & 1, size = (hw1 >> 5) & 3, L = (hw1 >> 4) & 1, rn = hw1 & 15, rt = (hw2 >> 12) & 15;
      if (size === 3) return null;
      let a, wb = null;
      if (rn === 15) {
        if (!L) return null;
        const off = hw2 & 0xfff; a = `${((PCv & ~3) + ((hw1 & 0x80) ? off : -off)) >>> 0}`;
      } else if (hw1 & 0x80) a = `((r[${rn}] + ${hw2 & 0xfff}) >>> 0)`;
      else if (hw2 & 0x800) {
        const P = (hw2 >> 10) & 1, U = (hw2 >> 9) & 1, W = (hw2 >> 8) & 1, off = hw2 & 255;
        const nb = `((r[${rn}] ${U ? '+' : '-'} ${off}) | 0)`;
        if (!P || W) { wb = nb; a = P ? `(nb >>> 0)` : `(r[${rn}] >>> 0)`; }
        else a = `(${nb} >>> 0)`;
      } else if ((hw2 & 0xfc0) === 0) a = `((r[${rn}] + (r[${hw2 & 15}] << ${(hw2 >> 4) & 3})) >>> 0)`;
      else return null;
      const pre = wb ? `const nb = ${wb}; ` : '';
      const W = wb ? ` r[${rn}] = nb;` : '';
      if (L) {
        if (rt === 15 && size !== 2) return { len: 4, code: `{ ${pre}${W} }` };
        const rdx = size === 0 ? (S ? `mi8[a]` : `m8[a]`) : size === 1 ? (S ? `rds16(a)` : `rdu16(a)`) : `rd32(a)`;
        if (rt === 15) return { len: 4, exit: true, code: `{ ${pre}const a = ${a}; const v = ${rdx};${W} return X(T(v), 1); }` };
        return { len: 4, code: `{ ${pre}const a = ${a}; const v = ${rdx};${W} r[${rt}] = v; }` };
      }
      if (rt === 15) return null;
      const st = size === 0 ? `m8[a] = v;` : size === 1 ? `wr16(a, v);` : `wr32(a, v);`;
      return { len: 4, code: `{ ${pre}const a = ${a}; const v = r[${rt}]; ${st}${W} }` };
    }
    if ((o2 & 0x70) === 0x20) {
      const rn = hw1 & 15, rd = (hw2 >> 8) & 15, rm = hw2 & 15, x1 = (hw1 >> 4) & 15, x2 = (hw2 >> 4) & 15;
      if (rd === 15 || rm === 15) return null;
      if (!(x1 & 8) && x2 === 0) {
        if (rn === 15) return null;
        const B = [
          `if (s < 32) { c = (v >>> (32 - s)) & 1; res = v << s; } else { c = s === 32 ? v & 1 : 0; res = 0; }`,
          `if (s < 32) { c = (v >>> (s - 1)) & 1; res = v >>> s; } else { c = s === 32 ? v >>> 31 : 0; res = 0; }`,
          `if (s < 32) { c = (v >> (s - 1)) & 1; res = v >> s; } else { c = v >>> 31; res = v >> 31; }`,
          `{ const k = s & 31; if (k) res = (v >>> k) | (v << (32 - k)); c = res >>> 31; }`][(x1 >> 1) & 3];
        return { len: 4, code: `{ const s = r[${rm}] & 255, v = r[${rn}]; let res = v, c = C; if (s) { ${B} } r[${rd}] = res; ${(x1 & 1) ? `N = res >>> 31; Z = res === 0 ? 1 : 0; C = c;` : ''} }` };
      }
      if (!(x1 & 8) && (x2 & 8)) {
        const rot = (x2 & 3) * 8, vx = rot ? `((v0 >>> ${rot}) | (v0 << ${32 - rot}))` : 'v0';
        let e;
        switch (x1 & 7) {
          case 0: e = `((v << 16) >> 16)`; break; case 1: e = `(v & 0xffff)`; break;
          case 4: e = `((v << 24) >> 24)`; break; case 5: e = `(v & 255)`; break;
          default: return null;
        }
        return { len: 4, code: `{ const v0 = r[${rm}], v = ${vx}; r[${rd}] = ${rn === 15 ? e : `(r[${rn}] + ${e}) | 0`}; }` };
      }
      if ((x1 & 0xc) === 8 && (x2 & 0xc) === 8) {
        switch (((x1 & 3) << 2) | (x2 & 3)) {
          case 4: return { len: 4, code: `{ const v = r[${rm}]; r[${rd}] = (v << 24) | ((v << 8) & 0xff0000) | ((v >> 8) & 0xff00) | ((v >>> 24) & 255); }` };
          case 5: return { len: 4, code: `{ const v = r[${rm}]; r[${rd}] = ((v << 8) & 0xff00ff00) | ((v >>> 8) & 0x00ff00ff); }` };
          case 7: return { len: 4, code: `{ const v = r[${rm}]; r[${rd}] = ((((v & 255) << 8) | ((v >> 8) & 255)) << 16) >> 16; }` };
          case 12: return { len: 4, code: `r[${rd}] = Math.clz32(r[${rm}]);` };
          default: return null;
        }
      }
      return null;
    }
    if ((o2 & 0x78) === 0x30) {
      const o1 = (hw1 >> 4) & 7, rn = hw1 & 15, ra = (hw2 >> 12) & 15, rd = (hw2 >> 8) & 15, rm = hw2 & 15, x2 = (hw2 >> 4) & 3;
      if (o1 !== 0 || rd === 15 || rn === 15 || rm === 15) return null;
      return { len: 4, code: `{ const p = Math.imul(r[${rn}], r[${rm}]); r[${rd}] = ${x2 === 1 ? `(r[${ra}] - p) | 0` : ra === 15 ? 'p' : `(p + r[${ra}]) | 0`}; }` };
    }
    if ((o2 & 0x78) === 0x38) {
      const o1 = (hw1 >> 4) & 7, x2 = (hw2 >> 4) & 15, rn = hw1 & 15, rm = hw2 & 15, hi = (hw2 >> 8) & 15;
      if (hi === 15 || rn === 15 || rm === 15) return null;
      if (o1 === 1 && x2 === 15) return { len: 4, code: `{ const a = r[${rn}], b = r[${rm}]; r[${hi}] = b === 0 ? 0 : (a === -2147483648 && b === -1) ? a : (a / b) | 0; }` };
      if (o1 === 3 && x2 === 15) return { len: 4, code: `{ const a = r[${rn}], b = r[${rm}]; r[${hi}] = b === 0 ? 0 : ((a >>> 0) / (b >>> 0)) >>> 0; }` };
      return null;
    }
    return null;
  }

  const MAXI = opts.maxInstr || 150;
  // A region: every address reachable from start by plain branches / fall-through, each compiled as a straight run
  // (a "case" of a dispatch switch). Calls, returns and computed jumps leave the region.
  function compile(start) {
    const cases = new Map(), work = [start];
    let total = 0;
    const out = a => `{ cnt += 0; return XF(N, Z, C, V, cnt, ${(a | 1) >>> 0}, 0); }`;
    while (work.length && total < MAXI) {
      const s0 = work.shift();
      if (cases.has(s0) || s0 >= end) continue;
      let pc = s0, n = 0, body = '', tail = null;
      for (;;) {
        if (n >= 400 || total + n >= MAXI) { tail = { go: pc }; break; }
        const d = one(pc);
        if (d === null) { tail = { go: pc }; break; }
        n++;
        if (d.br) {
          if (d.br.c === null) tail = { go: d.br.t };
          else tail = { c: d.br.c, t: d.br.t, f: d.br.f };
          pc += d.len; break;
        }
        if (d.exit) { body += d.code.replace(/\bX\(/g, `XF(N, Z, C, V, cnt, `) + '\n'; tail = { done: true }; if (d.call !== undefined) work.push(d.call); pc += d.len; break; }
        body += d.code + '\n';
        pc += d.len;
      }
      if (n === 0) { if (s0 === start) return null; cases.set(s0, null); continue; }
      total += n;
      cases.set(s0, { body, tail, n });
      if (tail.go !== undefined) work.push(tail.go);
      if (tail.c !== undefined) { work.push(tail.t); work.push(tail.f); }
    }
    const inR = a => { const c = cases.get(a); return c !== undefined && c !== null; };
    const jump = a => inR(a) ? `{ pc = ${a}; continue; }` : out(a);
    let sw = '';
    for (const [a, c] of cases) {
      if (!c) continue;
      let tl = '';
      if (c.tail.go !== undefined) tl = jump(c.tail.go);
      else if (c.tail.c !== undefined) tl = `if (${c.tail.c}) ${jump(c.tail.t)} ${jump(c.tail.f)}`;
      sw += `case ${a}: { cnt += ${c.n};\n${c.body}${tl} }\n`;
    }
    const full = `return function blk_${h(start)}(pc) {\nlet N = vm.N, Z = vm.Z, C = vm.C, V = vm.V, cnt = 0;\nfor (;;) { switch (pc) {\n${sw}default: return XF(N, Z, C, V, cnt, (pc | 1) >>> 0, 0);\n} }\n};`;
    let f;
    try { f = new Function('vm', 'r', 'm8', 'm16', 'm32', 'mi8', 'mi16', 'rd32', 'wr32', 'rdu16', 'rds16', 'wr16', 'hleAt', 'T', 'XF', 'JT', 'FN', full)(vm, r, m8, m16, m32, mi8, mi16, rd32, wr32, rdu16, rds16, wr16, hleAt, T, XF, t, fns); }
    catch (e) { if (opts.log) opts.log('jit compile error at ' + h(start) + ': ' + e.message + '\n' + full.slice(0, 3000)); return null; }
    const spans = [];
    for (const [a, c] of cases) if (c) spans.push(a);
    return { f, start, spans, cases, n: total, src: full };
  }
  function XF(N, Z, C, V, n, p, k) { vm.N = N; vm.Z = Z; vm.C = C; vm.V = V; vm.jk = k; vm.jn = n; return p; }
  function T(t) { return (t & 1) ? (t >>> 0) : ((t & ~3) >>> 0); }

  const jit = {
    t, fns, HOT, end, stats,
    compileAt(pc) {
      const b = compile(pc);
      if (!b) { t[pc >> 1] = -HOT - 1; stats.failed++; return; }
      const idx = fns.length; fns.push(b.f); blocks.push(b);
      stats.blocks++;
      for (const [a, c] of b.cases) if (c && t[a >> 1] <= 0) t[a >> 1] = idx;
      t[pc >> 1] = idx;
      for (const [a, c] of b.cases) if (c) { let e = a; for (let k = 0; k < c.n; k++) { e += (m16[e >> 1] >> 11) >= 29 ? 4 : 2; } c.end = e; for (let x = a; x < e; x += 2) cover[x >> 1] = 1; }
    },
    invalidate(addr) {
      if (!opts.invalidate) return;   // not needed: a stale call through a PLT stub still resolves correctly               // code at addr changed: drop every block that covers it
      if (!cover[addr >> 1] && !cover[(addr + 2) >> 1]) return;
      for (let i = 1; i < blocks.length; i++) {
        const b = blocks[i];
        if (!b) continue;
        let hit = false;
        for (const [a, c] of b.cases) if (c && addr + 4 > a && addr < c.end) { hit = true; break; }
        if (hit) { blocks[i] = null; fns[i] = dead; for (const [a, c] of b.cases) if (c && t[a >> 1] === i) t[a >> 1] = 0; stats.dropped++; }
      }
    },
    blocks,
  };
  const cover = new Uint8Array(t.length);
  // a dropped block may still be the target of a lookup already made: send it back to the interpreter
  function dead(pc) { vm.jk = 0; vm.jn = 0; return (pc | 1) >>> 0; }
  vm.jit = jit; vm.jd = 0;
  return jit;
}

if (typeof module !== 'undefined') module.exports = { installJIT };
if (typeof window !== 'undefined') window.installJIT = installJIT;
