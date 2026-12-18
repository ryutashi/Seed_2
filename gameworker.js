/* Runs SEED2 (ARM engine + JIT) on its own thread, so a slow frame (map loading) never blocks touches, sound or
   the screen on the page. The page sends input; this thread sends back frames, sounds, saves and notices. */
'use strict';
importScripts('fflate.min.js', 'zipread.js', 'armvm.js', 'simd.js', 'jit.js', 'seedgame.js');

let game = null, running = false, timer = 0, next = 0, fatal = false, frames = 0, fpsT = 0, logs = 0;
const pool = [];                                  // frame buffers the page has handed back
const post = (m, t) => self.postMessage(m, t || []);
const crash = e => { fatal = true; running = false; clearTimeout(timer); post({ type: 'crash', message: String(e && e.message || e), stack: String(e && e.stack || '') }); };

/* The original loop was: draw, then sleep(sleepTime), then wait for the 60 Hz screen. The game sets sleepTime 24 by
   default, which gives 30 frames per second; its own speed option changes sleepTime. */
const interval = () => Math.max(1, Math.ceil((game.sleepTime + 8) / (1000 / 60))) * (1000 / 60);

function sendFrame(work, n) {
  const p = game.screen;
  if (!p) { post({ type: 'tick', work, n }); return; }
  const buf = pool.pop() || new ArrayBuffer(400 * 240 * 2);
  const out = new Uint16Array(buf), m16 = game.vm.m16;
  for (let y = 0, s = p >>> 1, d = 0; y < 240; y++, s += 512, d += 400) out.set(m16.subarray(s, s + 400), d);
  post({ type: 'frame', buf, work, n }, [buf]);
}
function tick() {
  timer = 0;
  if (!running || fatal) return;
  const iv = interval(), t0 = performance.now();
  let n = 0;
  try {
    while (t0 >= next && n < 2) { game.tick(); next += iv; n++; frames++; }
    if (t0 - fpsT >= 1000) { game.frameRate(Math.max(1, Math.round(frames * 1000 / (t0 - fpsT)))); frames = 0; fpsT = t0; }
  } catch (e) { crash(e); return; }
  const t1 = performance.now();
  if (t1 - next > iv * 3) next = t1;              // after a long load: do not rush to catch up
  if (n) sendFrame(t1 - t0, n);
  timer = setTimeout(tick, Math.max(0, next - performance.now()));
}
function start() { if (running || fatal || !game) return; running = true; next = fpsT = performance.now(); frames = 0; tick(); }
function stop() { running = false; if (timer) clearTimeout(timer); timer = 0; }

self.onmessage = async ev => {
  const m = ev.data;
  switch (m.type) {
    case 'boot': {
      try {
        const zip = openZip(await m.blob.arrayBuffer()), assets = {};
        for (const n of zip.entries.keys()) if (/^assets\/[^/]+\/[^/]+$/.test(n)) assets[n.slice(7)] = zip.read(n);
        game = new SeedGame({
          so: zip.read('lib/armeabi/libndk_seed_two.so'), assets, saves: m.files, now: () => Date.now(),
          onSave: (k, d) => { const c = d ? d.slice() : null; post({ type: 'save', k, d: c }, c ? [c.buffer] : []); },
          onSound: (name, bgm, loop) => post({ type: 'snd', name, bgm, loop }),
          onVolume: v => post({ type: 'vol', v }),
          onPurchase: p => post({ type: 'bought', p }),
          log: s => { if (logs++ < 50) console.warn(s); },
        });
        if (m.jit) { try { installJIT(game.vm, {}); } catch (e) { console.warn('jit', e); } }
        game.boot(m.korean);
        game.frameRate(30);
        post({ type: 'ready' });
      } catch (e) { post({ type: 'bootFail', message: String(e && e.message || e) }); }
      break;
    }
    case 'run': start(); break;
    case 'halt': stop(); break;
    case 'touch': if (game && !fatal) game.touch(m.a, m.x, m.y); break;
    case 'buf': if (pool.length < 4) pool.push(m.buf); break;
  }
};
