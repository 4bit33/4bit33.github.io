// Shared by index.html and 404.html.
const root = document.documentElement;
document.querySelector("#lang").onclick = () => { root.lang = root.lang === "uk" ? "en" : "uk"; try { localStorage.lang = root.lang; } catch {} };
// ---- A floor of tiles under the whole page. Slow waves make them grow and shine; they rise into cubes under the pointer, runs round the project you look at,
// and a click sends a ripple. The four big cubes of the logo follow the same rules.
const { exp, cos, sin, min, max, ceil, floor, hypot, PI } = Math;
const cv = document.querySelector("#floor"), g = cv.getContext("2d");
const PAD = 160; // spare canvas above and below the screen
let U, K, UP; // half width and half height of a tile, and its lift
const DARK = [20, 21, 27], LIGHT = [201, 205, 212], PINK = [255, 92, 138];
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
const REST = [36, 39, 48], CREST = [112, 117, 133], LEVELS = 14;
const wide = (e) => 1.8 + e * U * .78; // half width of a flat tile
const wave = (x, y) => { // 0..1: slow folds, like cloth
  const f = .5 * sin(x * .0042 + 1.4 * sin(y * .0034 + now * .3) + now * .4) + .5 * sin((x * .6 + y) * .0037 - now * .26 + 1.2 * sin(x * .0027 - now * .18));
  return f > .1 ? ((f - .1) / .9) ** 1.4 * .8 : 0;
};
const css = (c) => `rgb(${c[0] | 0},${c[1] | 0},${c[2] | 0})`;
const cards = [...document.querySelectorAll("article")].map((el) => ({
  el, on: 0, rgb: getComputedStyle(el).getPropertyValue("--glow").match(/[0-9a-f]{2}/gi).map((h) => parseInt(h, 16)),
}));
// The round digits. 3: left and right end of every row in half tiles, from its middle row outwards (the same up and down).
const THREE = [[-2, 2], [-2, 3], [-2, 4], [-2, 5], [2, 6], [2, 6], [2, 6], [1, 6], [-4, 6], [-5, 6], [-6, 6], [-6, 5], [-6, 4], [-5, 3], [-2, 2]];
// x: half tiles from the middle of the digit, y: rows from its middle.
const DIGITS = {
  0: (x, y) => { y = Math.abs(y); x = Math.abs(x); return y <= 14 && x <= min(6, 16 - y) && (y > 7 || x > (y === 7 ? 0 : 1)); },
  3: (x, y) => { const r = THREE[Math.abs(y)]; return r && x >= r[0] && x <= r[1]; },
  4: (x, y) => y >= -14 && y <= 14 && (x >= 1 && x <= 5 || y >= 3 && y <= 9 && x >= -8 && x <= 7 || y < 3 && x <= 1 && x >= -6.5 - y / 2 && x <= -2 - y / 2),
};
const plate = document.querySelector("#sign"), number = [...plate.dataset.n].map((d, k, all) => [DIGITS[d], (2 * k - all.length + 1) * 9]); // [shape, half tiles from the middle]
const soft = (a, b, x) => { x = max(0, min(1, (x - a) / (b - a))); return x * x * (3 - 2 * x); };
const logo = [...document.querySelectorAll(".cube use")].map((el) => ({ el, h: 0, v: 0 }));
const rings = [], ptr = { x: 0, y: 0, cx: 0, cy: 0, seen: -9, mouse: false, touch: false, scrolled: -9, power: 1 };
let W, VH, pageH, canvasH, dpr, cols, rows, h, v, hot, near, fade, phase, unit, sign, glow, quiet, lift, offset = -1e9, lead = 0, now = 0;

function layout() {
  W = cv.clientWidth; VH = innerHeight; pageH = document.body.offsetHeight; dpr = min(2, devicePixelRatio || 1);
  canvasH = min(pageH, VH + 2 * PAD); cv.style.height = canvasH + "px"; cv.width = W * dpr; cv.height = canvasH * dpr; offset = -1e9; lead = 0;
  U = min(W < 700 ? min(13, W / 36) : 20, number.length > 2 ? W / 57 : 20); K = U / Math.sqrt(3); UP = U * 1.3;
  cols = ceil(W / U / 2) + 1; rows = ceil(pageH / K) + 2; const n = cols * rows;
  h = new Float32Array(n); v = new Float32Array(n); hot = new Float32Array(n);
  quiet = new Float32Array(n).fill(1); lift = new Float32Array(n).fill(1);
  // The closest project of every tile and, n places further, the second closest: their colours blend between them. -2: a project covers the tile.
  near = new Int8Array(2 * n).fill(-1); fade = new Float32Array(2 * n); phase = new Float32Array(2 * n);
  for (const c of cards) { const b = c.el.getBoundingClientRect(); c.box = [b.left, b.top + scrollY, b.right, b.bottom + scrollY]; }
  for (let i = 0; i < n; i++) {
    const x = tileX(i), y = tileY(i); let best = 90, second = 90;
    cards.forEach(({ box: [l, t, r, b] }, k) => {
      if (x > l + U && x < r - U && y > t + UP + K && y < b - K) return void (near[i] = -2, best = -1);
      const px = min(r, max(l, x)), py = min(b, max(t, y)), d = hypot(x - px, y - py);
      if (d >= second) return;
      let j = i + n;
      if (d < best) { near[j] = near[i]; fade[j] = fade[i]; phase[j] = phase[i]; second = best; best = d; j = i; } else second = d;
      near[j] = k; fade[j] = exp(-((d / 40) ** 2));
      const w = r - l, ht = b - t, along = py - t < 1 ? px - l : r - px < 1 ? w + py - t : b - py < 1 ? w + ht + r - px : 2 * w + ht + b - py;
      phase[j] = along / (2 * (w + ht)) * 2 * PI * max(1, Math.round((w + ht) / 330));
    });
  }
  // The number is cut out of the floor. Its digits stand a whole number of tiles apart, so equal ones are the same.
  const a = plate.getBoundingClientRect(), row = Math.round((a.top + scrollY + a.height / 2) / K);
  let mid = Math.round(W / 2 / U); if ((mid + row + number[0][1]) % 2) mid++; // keeps the middle of every digit on a tile
  sign = new Uint8Array(n); glow = new Float32Array(n);
  for (let i = 0; i < n; i++) {
    const x = Math.round(tileX(i) / U) - mid, y = floor(i / cols) - row;
    sign[i] = number.some(([has, at]) => has(x - at, y));
    glow[i] = exp(-((hypot(max(0, Math.abs(x) - number.at(-1)[1] - 6), max(0, Math.abs(y) - 14) * .6) / (5.5 * max(1, 10 / U))) ** 2));
  }
  let cx, cy = pageH, shape = [];
  if (logo.length) {
    const b = document.querySelector(".cube").getBoundingClientRect(); unit = min(b.width / 280, b.height / 252);
    cx = b.left + b.width / 2; cy = b.top + scrollY + b.height / 2 - 34 * unit;
    [[0, -35], [-61, 0], [61, 0], [0, 35]].forEach(([x, y], i) => { logo[i].x = cx + x * unit; logo[i].y = cy + y * unit; });
    shape = [[0, -70], [122, 0], [122, 72], [0, 142], [-122, 72], [-122, 0]].map(([x, y]) => [cx + x * unit, cy + y * unit]);
  }

  // The floor stays calm round the words, and does not rise right next to the logo and the keys, which would cut the cubes.
  const areas = (css) => [...document.querySelectorAll(css)].map((el) => { const q = document.createRange(); q.selectNodeContents(el); const a = q.getBoundingClientRect(); return [a.left, a.top + scrollY, a.right, a.bottom + scrollY]; });
  const gap = (list, x, y) => min(...list.map(([l, t, r, b]) => hypot(max(l - x, 0, x - r), max(t - y, 0, y - b))));
  const words = areas("#who > *"), keys = areas(".key");
  const far = W < 700 ? 44 : 90;
  for (let i = 0; i < n && tileY(i) < cy + 600; i++) {
    const x = tileX(i), y = tileY(i);
    const out = !logo.length ? 99 : max(...shape.map(([x1, y1], k) => { const [x2, y2] = shape[(k + 1) % 6]; return ((x - x1) * (y2 - y1) - (y - y1) * (x2 - x1)) / hypot(x2 - x1, y2 - y1); }));
    if (out < -U) near[i] = -2;
    quiet[i] = min(quiet[i], .08 + .92 * soft(8, far, gap(words, x, y))); lift[i] = min(quiet[i], soft(6, 64, out), .12 + .88 * soft(10, 70, gap(keys, x, y)));
  }
}
const tileX = (i) => (i % cols) * 2 * U + (floor(i / cols) & 1) * U, tileY = (i) => floor(i / cols) * K;
const away = (x, y, p) => hypot(x - p.x, (y - p.y) * 1.6); // distance on the floor, not on the screen
const ripple = (x, y) => { let e = 0; for (const q of rings) { const age = now - q.t, z = (away(x, y, q) - age * 430) / 48; e = max(e, .8 * exp(-z * z) * (1 - age / 4)); } return e; };
const seenRows = () => [max(0, floor((scrollY - 40) / K)), min(rows, ceil((scrollY + VH + UP + 40) / K))];

function step(dt) {
  now += dt; VH = innerHeight;
  while (rings.length && now - rings[0].t > 4) rings.shift();
  const melt = ptr.touch && now - ptr.scrolled < .5; // a finger that scrolls does not drag the hill over the page
  ptr.power += (!melt - ptr.power) * min(1, dt * (melt ? 14 : 2.5));
  const idle = !ptr.mouse && now - ptr.seen > 6, k = ptr.power < .05 ? 1 : 1 - exp(-dt * (idle ? 1.6 : 16)); // no mouse on the page, or a phone: it wanders by itself
  ptr.x += ((idle ? W * (.5 + .46 * sin(now * .31)) : ptr.cx) - ptr.x) * k;
  ptr.y += (scrollY + (idle ? VH * (.5 + .42 * sin(now * .47 + 1)) : ptr.cy) - ptr.y) * k;
  // One project glows: the one under the mouse or right next to it. Without a mouse, the one in the middle of the screen.
  const py = scrollY + (ptr.mouse ? ptr.cy : VH / 2); let lit, closest = 60;
  for (const c of cards) { const [l, t, r, b] = c.box, d = hypot(ptr.mouse ? max(l - ptr.cx, 0, ptr.cx - r) : 0, max(t - py, 0, py - b)); if (d < closest) { closest = d; lit = c; } }
  for (const c of cards) c.on += ((c === lit) - c.on) * min(1, dt * 5);

  const n = h.length, [r0, r1] = seenRows(); h.fill(0, 0, r0 * cols); h.fill(0, r1 * cols);
  // The bright tile is the one whose top, already lifted, is right under the pointer: there this is at most 1.
  const mx = ptr.mouse ? ptr.cx : ptr.x, my = ptr.mouse ? scrollY + ptr.cy : ptr.y, under = (i) => Math.abs(tileX(i) - mx) / U + Math.abs(tileY(i) - h[i] * UP - my) / K;
  let best = lead, least = under(lead) - .1;
  for (let i = r0 * cols; i < r1 * cols; i++) {
    if (near[i] === -2) continue;
    const x = tileX(i), y = tileY(i), d = away(x, y - UP, ptr), u = under(i);
    if (u < least) { least = u; best = i; }
    let to = d < 260 ? ptr.power * exp(-((d / 95) ** 2)) : 0;
    if (rings.length) to = max(to, ripple(x, y));
    to *= lift[i];
    for (let j = i; j < 2 * n && near[j] >= 0; j += n) { const { on } = cards[near[j]]; if (on > .01) to = max(to, on * fade[j] * (.3 + .5 * (.5 + .5 * cos(phase[j] - now * 1.7)) ** 2)); }
    v[i] += ((to - h[i]) * 90 - v[i] * 14) * dt; h[i] += v[i] * dt;
    hot[i] += ((i === lead && u < 1.2 && ptr.power > .5 ? min(1, lift[i] * 2) : 0) - hot[i]) * min(1, dt * (i === lead ? 30 : 12));
  }
  lead = best;
  for (const b of logo) {
    const to = max(ptr.power * exp(-((away(b.x, b.y, ptr) / (75 * unit)) ** 2)), ripple(b.x, b.y));
    b.v += ((to - b.h) * 70 - b.v * 12) * dt; b.h += b.v * dt;
  }
}

const quad = (color, a, b, c, d, e, f, k, l) => { g.fillStyle = color; g.beginPath(); g.moveTo(a, b); g.lineTo(c, d); g.lineTo(e, f); g.lineTo(k, l); g.fill(); };
function draw() {
  const want = max(0, min(pageH - canvasH, Math.round((scrollY - PAD) / 8) * 8));
  if (want !== offset) { offset = want; cv.style.transform = `translateY(${offset}px)`; }
  g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, canvasH); g.translate(0, -offset);
  const first = max(0, floor((offset - 40) / K)) * cols, last = min(rows, ceil((offset + canvasH + 40) / K)) * cols;
  const flat = Array.from({ length: LEVELS }, () => []), up = [];
  for (let i = first; i < last; i++) {
    if (near[i] === -2) continue;
    const x = tileX(i), y = tileY(i), e = sign[i] ? 0 : max(wave(x, y) * quiet[i], glow[i] * (.66 + .16 * sin(x * .006 + y * .009 - now * .8)));
    if (h[i] > .02 || hot[i] > .02) up.push(i, e); else if (!sign[i]) flat[e * (LEVELS - 1) | 0].push(x, y);
  }
  flat.forEach((list, n) => {
    const e = n / (LEVELS - 1), w = wide(e), q = w * K / U; g.fillStyle = css(mix(REST, CREST, e)); g.beginPath();
    for (let k = 0; k < list.length; k += 2) { const x = list[k], y = list[k + 1]; g.moveTo(x - w, y); g.lineTo(x, y - q); g.lineTo(x + w, y); g.lineTo(x, y + q); g.closePath(); if (k % 48 === 46) { g.fill(); g.beginPath(); } } // 24 tiles at a time: Chrome is slow at one huge path
    g.fill();
  });
  for (let j = 0; j < up.length; j += 2) {
    const i = up[j], e = up[j + 1], x = tileX(i), y = tileY(i), k = max(0, min(1, h[i])), t = y - max(0, h[i]) * UP, c = cards[near[i]], c2 = cards[near[i + h.length]];
    const w = wide(e) + (U - 1.2 - wide(e)) * min(1, max(k * 2.4, hot[i])), q = w * K / U, by = exp(-((away(x, y - UP, ptr) / 110) ** 2)), t1 = c ? max(c.on, by) * fade[i] : 0, t2 = c2 ? max(c2.on, by) * fade[i + h.length] : 0, tint = min(1, t1 + t2);
    const lamp = sign[i] ? PINK : mix(tint ? mix(LIGHT, t2 ? mix(c.rgb, c2.rgb, t2 / (t1 + t2)) : c.rgb, tint) : LIGHT, c ? mix(PINK, c.rgb, soft(0, .3, t1)) : PINK, hot[i]), from = sign[i] ? DARK : mix(REST, CREST, e);
    const side = mix([95, 98, 110], lamp, max(tint, hot[i], sign[i]) * .5);
    quad(css(mix(DARK, side, k * .5)), x - w, t, x, t + q, x, y + q, x - w, y);
    quad(css(mix(DARK, side, k * .28)), x + w, t, x, t + q, x, y + q, x + w, y);
    quad(css(mix(from, lamp, max(k ** (2.2 - max(tint, sign[i])), hot[i]))), x, t - q, x + w, t, x, t + q, x - w, t);
  }
  for (const b of logo) b.el.setAttribute("transform", `translate(0 ${(-24 * b.h).toFixed(2)})`);
}

const calm = matchMedia("(prefers-reduced-motion: reduce)").matches; // then the floor stands still
let last = 0;
const frame = (t) => { step(min(.04, (t - last) / 1000)); last = t; draw(); requestAnimationFrame(frame); };
for (const type of ["pointermove", "pointerdown"]) addEventListener(type, (e) => { ptr.cx = e.clientX; ptr.cy = e.clientY; ptr.seen = now; ptr.touch = e.pointerType !== "mouse"; if (!ptr.touch) ptr.mouse = true; });
document.documentElement.addEventListener("pointerleave", () => { ptr.seen = min(ptr.seen, now - 5); ptr.mouse = false; });
addEventListener("click", (e) => { if (e.detail) rings.push({ x: e.clientX, y: e.clientY + scrollY, t: now }); if (rings.length > 4) rings.shift(); }); // every wave lifts more tiles
addEventListener("scroll", () => { ptr.scrolled = now; if (calm) draw(); }, { passive: true });
for (const b of logo) b.el.addEventListener("click", () => b.el.classList.toggle("on"));
new ResizeObserver(() => { layout(); draw(); }).observe(document.body);
layout(); draw();
if (!calm) {
  rings.push({ x: logo[3]?.x ?? W / 2, y: logo[3]?.y ?? plate.offsetTop + plate.offsetHeight / 2, t: .3 });
  requestAnimationFrame((t) => { last = t; frame(t); });
}
