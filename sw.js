// Offline cache for the player files (the APK itself stays in IndexedDB on the device).
const VERSION = 'seed2-player-4';
const FILES = ['./', 'index.html', 'manifest.webmanifest', 'fflate.min.js', 'zipread.js', 'simd.js', 'armvm.js', 'jit.js', 'seedgame.js', 'gameworker.js', 'icon-180.png', 'icon-192.png', 'icon-512.png'];
self.addEventListener('install', e => { e.waitUntil(caches.open(VERSION).then(c => c.addAll(FILES)).then(() => self.skipWaiting())); });
// only this player's own old caches: other players on the same github.io address keep theirs
self.addEventListener('activate', e => { e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k.startsWith('seed2-player-') && k !== VERSION).map(k => caches.delete(k)))).then(() => self.clients.claim())); });
self.addEventListener('fetch', e => {
  if (e.request.method !== 'GET' || new URL(e.request.url).origin !== location.origin) return;
  // network first so updates pushed to GitHub show up; cache when offline
  e.respondWith(fetch(e.request).then(r => { if (r.ok) { const c = r.clone(); caches.open(VERSION).then(x => x.put(e.request, c)); } return r; }).catch(() => caches.open(VERSION).then(x => x.match(e.request, { ignoreSearch: true }))));
});
