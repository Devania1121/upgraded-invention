/* Arah Pasar: penerima notifikasi */
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));
self.addEventListener('push', e => {
  let d = {};
  try { d = e.data.json() } catch { d = { t: 'Arah Pasar', b: e.data ? e.data.text() : '' } }
  e.waitUntil(self.registration.showNotification(d.t || 'Arah Pasar', { body: d.b || '', tag: d.g || undefined, renotify: !!d.g, icon: 'icon.png', badge: 'icon.png' }));
});
self.addEventListener('notificationclick', e => {
  e.notification.close();
  e.waitUntil(self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(l => l.length ? l[0].focus() : self.clients.openWindow('./')));
});
