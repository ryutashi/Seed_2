'use strict';
/* ---------- APK (zip) reader: central directory + synchronous inflate on demand ---------- */
function openZip(buf) {
  const u8 = new Uint8Array(buf), dv = new DataView(buf);
  let eocd = -1;
  for (let i = u8.length - 22; i >= Math.max(0, u8.length - 65557); i--) if (dv.getUint32(i, true) === 0x06054b50) { eocd = i; break; }
  if (eocd < 0) throw new Error('APK(zip) 파일이 아니에요.');
  const n = dv.getUint16(eocd + 10, true); let p = dv.getUint32(eocd + 16, true);
  const entries = new Map(), td = new TextDecoder();
  for (let i = 0; i < n; i++) {
    if (dv.getUint32(p, true) !== 0x02014b50) throw new Error('APK 목차가 손상됐어요.');
    const method = dv.getUint16(p + 10, true), csize = dv.getUint32(p + 20, true), size = dv.getUint32(p + 24, true);
    const nl = dv.getUint16(p + 28, true), el = dv.getUint16(p + 30, true), cl = dv.getUint16(p + 32, true), lho = dv.getUint32(p + 42, true);
    const name = td.decode(u8.subarray(p + 46, p + 46 + nl));
    entries.set(name, { method, csize, size, lho });
    p += 46 + nl + el + cl;
  }
  const read = name => {
    const e = entries.get(name); if (!e) return null;
    const q = e.lho + 30 + dv.getUint16(e.lho + 26, true) + dv.getUint16(e.lho + 28, true);
    const raw = u8.subarray(q, q + e.csize);
    if (e.method === 0) return raw.slice();
    if (e.method === 8) return fflate.inflateSync(raw, { out: new Uint8Array(e.size) });
    throw new Error('지원하지 않는 압축 방식: ' + name);
  };
  return { entries, read, has: n => entries.has(n), size: n => { const e = entries.get(n); return e ? e.size : 0; } };
}

if (typeof self !== 'undefined') self.openZip = openZip;
