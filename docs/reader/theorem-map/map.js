"use strict";
const data = JSON.parse(document.getElementById("theorems").textContent);

const $ = (id) => document.getElementById(id),
  N = (i) => data.nodes[i - 1],
  pad = (i) => String(i).padStart(2, "0");
const esc = (s) =>
  s.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;");
const groups = [
  [
    "Rounds & Lower Bounds",
    "#92d7bb",
    [
      [3, 4, 5, 8, 9],
      [1, 6, 7, 10, 12],
      [2, 13, 14, 11, 15],
    ],
  ],
  [
    "Shared Memory",
    "#d8bf8c",
    [
      [23, 24, 26, 27, 22],
      [25, 18, 19, 20, 21],
    ],
  ],
  [
    "Executions & Protocols",
    "#8ccada",
    [
      [16, 17, 28, 30, 31],
      [0, 29, 0, 32, 34],
      [38, 0, 0, 33, 0],
    ],
  ],
  ["Causality & Links", "#ceb0e7", [[35, 36, 37, 44, 45]]],
  [
    "Consensus & Time",
    "#edac85",
    [
      [39, 41, 42, 48, 49],
      [40, 43, 46, 47, 50],
    ],
  ],
];
const ps = {},
  w = 192,
  h = 68,
  dx = 240,
  dy = 108;
const short = (s) => s.split(".").at(-1);
const file = (name) => {
  const x = data.refs[name];
  return (
    "https://github.com/substratum-labs/distributed-algorithms-in-lean/blob/main/" +
    x.file +
    "#L" +
    x.line
  );
};
const link = (n, label) =>
  '<a class="link" target="_blank" rel="noopener" href="' + file(n) + '">' + label + " ↗</a>";
const idx = new Map(data.nodes.map((n) => [n.name, n]));

function box(id) {
  const { x, y } = ps[id],
    n = N(id),
    s = n.label;
  const words = s.split(" ");
  let split = 0;
  if (s.length > 20) {
    for (let i = 1; i < words.length; i++) {
      if (
        !split ||
        Math.abs(words.slice(0, i).join(" ").length - s.length / 2) <
          Math.abs(words.slice(0, split).join(" ").length - s.length / 2)
      )
        split = i;
    }
  }
  const lines = split ? [words.slice(0, split).join(" "), words.slice(split).join(" ")] : [s];
  const title = lines
    .map(
      (text, i) =>
        '<text x="12" y="' +
        (lines.length === 1 ? 48 : 40 + 18 * i) +
        '" class="title">' +
        esc(text) +
        "</text>",
    )
    .join("");
  return (
    '<g role="button" tabindex="0" class="node" data-id="' +
    id +
    '" transform="translate(' +
    x +
    " " +
    y +
    ')" aria-label="' +
    s +
    '"><title>' +
    esc(n.name) +
    '</title><rect width="' +
    w +
    '" height="' +
    h +
    '" rx="8"/><text x="12" y="22" class="number">CH ' +
    pad(n.ch) +
    "</text>" +
    title +
    "</g>"
  );
}
function wire(e, k) {
  const a = ps[e.a],
    b = ps[e.b],
    x = a.x + w,
    y = a.y + h / 2,
    u = b.x,
    v = b.y + h / 2;
  let d = "M" + x + " " + y + "H" + (u - 4),
    cx = (x + u) / 2,
    cy = y;
  if (a.y !== b.y) {
    const sx = a.x + w / 2,
      ex = b.x + w / 2,
      gap = (a.y + b.y + h) / 2;
    if (e.a === 3 && e.b === 7) {
      d = "M" + (x - 29) + " " + (a.y + h) + " V" + (gap - 12) + " H" + ex + " V" + (b.y - 4);
      cx = x + 145;
      cy = gap - 12;
    } else if (e.a === 3 && e.b === 6) {
      d = "M" + sx + " " + (a.y + h) + " V" + gap + " H" + (u + w / 2) + " V" + (b.y - 4);
      cx = sx;
      cy = gap;
    } else if (e.a === 11 || e.a === 40) {
      d = "M" + sx + " " + a.y + " V" + gap + " H" + ex + " V" + (b.y + h + 4);
      cx = x + 24;
      cy = gap;
    } else if (e.a === 23 && e.b === 25) {
      d = "M" + sx + " " + (a.y + h) + " V" + (b.y - 4);
      cx = sx;
      cy = gap;
    } else if (e.a === 16 && e.b === 29) {
      d = "M" + sx + " " + (a.y + h) + " V" + v + " H" + (u - 4);
      cx = sx;
      cy = gap;
    } else if (e.a === 29 && e.b === 30) {
      d = "M" + x + " " + y + " H" + (x + 24) + " V" + gap + " H" + ex + " V" + (b.y + h + 4);
      cx = x + 100;
      cy = gap;
    } else if (e.a === 28 && e.b === 32) {
      d = "M" + (x - 30) + " " + (a.y + h) + " V" + v + " H" + (u - 4);
      cx = x + 5;
      cy = v;
    } else if (e.a === 33 && e.b === 34) {
      d = "M" + x + " " + y + " H" + ex + " V" + (b.y + h + 4);
      cx = ex;
      cy = gap;
    } else {
      d = "M" + sx + " " + (a.y + (a.y < b.y ? h : 0)) + " V" + v + " H" + (u - 4);
      cx = sx;
      cy = gap;
    }
  }
  const count = e.path.length - 1;
  return (
    '<g class="edge ' +
    (count > 1 ? "multi" : "") +
    '" data-edge="' +
    k +
    '" tabindex="0" role="button" aria-label="' +
    esc(N(e.a).label) +
    " → " +
    esc(N(e.b).label) +
    '"><title>' +
    esc(N(e.a).label) +
    " → " +
    esc(N(e.b).label) +
    " · " +
    stepsLabel(e) +
    '</title><path class="hit" d="' +
    d +
    '"/><path class="line" d="' +
    d +
    '" marker-end="url(#end' +
    a.g +
    ')"/><circle cx="' +
    cx +
    '" cy="' +
    cy +
    '" r="10"/><text x="' +
    cx +
    '" y="' +
    (cy + 4) +
    '">' +
    count +
    "</text></g>"
  );
}
groups.forEach(([title, color, grid], g) => {
  $("filter").add(new Option(title, g));
  const ids = grid.flat().filter(Boolean);
  grid.forEach((row, r) =>
    row.forEach((id, c) => {
      if (id) ps[id] = { x: c * dx + 4, y: r * dy + 16, g };
    }),
  );
  const lines = data.edges.map((e, k) => (ids.includes(e.a) ? wire(e, k) : "")).join("");
  $("lanes").insertAdjacentHTML(
    "beforeend",
    '<section class="lane" style="--t:' +
      color +
      '"><h3>' +
      title +
      '</h3><div class="scroll"><svg viewBox="0 0 1160 ' +
      (grid.length * dy - 12) +
      '"><defs><marker id="end' +
      g +
      '" markerWidth="5" markerHeight="5" refX="4.5" refY="2.5" orient="auto"><path d="M0 0L5 2.5L0 5Z" fill="' +
      color +
      '"/></marker></defs>' +
      lines +
      ids.map(box).join("") +
      "</svg></div></section>",
  );
});
for (let i = 1; i <= 25; i++) $("chapter").add(new Option("Chapter " + i, i));
const panel = $("panel");
function show(html, pop = true) {
  panel.innerHTML =
    '<button class="mini" id="close" onclick="this.parentNode.classList.remove(\'pop\')">Close ↓</button>' +
    html;
  panel.classList.toggle("pop", pop);
  panel.scrollTop = 0;
}
function mark(ids, es) {
  document.querySelectorAll(".node").forEach((el) => {
    const id = +el.dataset.id;
    el.classList.toggle("on", ids.includes(id));
    el.classList.toggle(
      "near",
      es.some((e) => e.a === id || e.b === id),
    );
  });
  document
    .querySelectorAll(".edge")
    .forEach((el) => el.classList.toggle("on", es.includes(data.edges[+el.dataset.edge])));
}
function source(n) {
  const x = data.refs[n];
  return "<pre>" + esc(x.code) + "</pre>" + link(n, x.file.split("/").at(-1) + " · L" + x.line);
}
function stepsLabel(e) {
  return e.path.length === 2 ? "1 step" : e.path.length - 1 + " steps";
}
function edge(k, pop = true) {
  const e = data.edges[k],
    a = N(e.a),
    b = N(e.b);
  mark([e.a, e.b], [e]);
  show(
    '<div class="eyebrow">LEAN PATH · ' +
      stepsLabel(e) +
      "</div><h2>" +
      a.label +
      " → " +
      b.label +
      "</h2><p>Start with the conclusion. Each step directly references the next. Expand any step to read the Lean source.</p><hr>" +
      [...e.path]
        .reverse()
        .map((n, i) => {
          const x = data.refs[n],
            node = idx.get(n);
          return (
            (i ? '<div class="divider">↓ references</div>' : "") +
            '<details class="step"><summary>' +
            (node ? node.label : esc(short(n))) +
            "<code>" +
            esc(n) +
            "</code></summary>" +
            source(n) +
            "</details>"
          );
        })
        .join("") +
      way(b, "Conclusion") +
      way(a, "Prerequisite"),
    pop,
  );
}
function way(n, s) {
  return (
    '<button class="way" onclick="pick(' + n.id + ')">' + n.label + "<span>" + s + " ↗</span></button>"
  );
}
function pick(id, pop = true) {
  const n = N(id),
    es = data.edges.filter((e) => e.a === id || e.b === id);
  mark([id], es);
  const side = (to) =>
    es
      .filter((e) => (to ? e.b : e.a) === id)
      .map(
        (e) =>
          '<button class="way" onclick="edge(' +
          data.edges.indexOf(e) +
          ')">' +
          N(to ? e.a : e.b).label +
          "<span>" +
          stepsLabel(e) +
          " ↗</span></button>",
      )
      .join("");
  const before = side(true),
    after = side(false);
  show(
    '<div class="eyebrow">CH ' +
      pad(n.ch) +
      " / THEOREM</div><h2>" +
      n.label +
      "</h2><code>" +
      esc(n.name) +
      "</code><hr><p>" +
      esc(data.refs[n.name].note) +
      "</p>" +
      (before ? "<h3>Uses</h3>" + before : "") +
      (after ? "<h3>Used by</h3>" + after : "") +
      (!es.length
        ? '<p class="hint">No other selected theorem is linked to this one. Open the source to see the full proof.</p>'
        : "") +
      "<hr><details><summary>Lean statement and proof</summary>" +
      source(n.name) +
      "</details>" +
      link(n.name, "View source on GitHub") +
      '<br><a class="link" href="index.en.html#graph/' +
      encodeURIComponent(n.name) +
      '">Explore the proof graph ↗</a>',
    pop,
  );
}
function activate(el, fn) {
  el.onclick = fn;
  el.onkeydown = (e) => {
    if (e.key === "Enter" || e.key === " ") {
      e.preventDefault();
      fn();
    }
  };
}
document.querySelectorAll(".node").forEach((el) => activate(el, () => pick(+el.dataset.id)));
document.querySelectorAll(".edge").forEach((el) => activate(el, () => edge(+el.dataset.edge)));
function filter() {
  const q = $("q").value.toLowerCase().trim(),
    g = +$("filter").value,
    c = +$("chapter").value;
  const ids = data.nodes
    .filter(
      (n) =>
        (!c || n.ch === c) &&
        (g < 0 || ps[n.id].g === g) &&
        [n.label, n.name, data.refs[n.name].note].join(" ").toLowerCase().includes(q),
    )
    .map((n) => n.id);
  document.querySelectorAll(".lane").forEach((el, i) => (el.hidden = !ids.some((id) => ps[id].g === i)));
  document
    .querySelectorAll(".node")
    .forEach((el) => el.classList.toggle("faded", !ids.includes(+el.dataset.id)));
  $("hits").innerHTML = ids.length
    ? c || q
      ? ids.map((id) => '<button onclick="pick(' + id + ')">' + N(id).label + "</button>").join("")
      : ""
    : "No matches. Try a different search or filter.";
  panel.classList.remove("pop");
  mark([], []);
  show(
    '<div class="eyebrow">THEOREMS / ' +
      ids.length +
      "</div><h2>Choose a theorem</h2><p>Select a theorem for its statement or a numbered edge for its proof path.</p>" +
      ids.map((id) => way(N(id), "CH " + pad(N(id).ch))).join(""),
    false,
  );
}
$("q").oninput = filter;
$("filter").onchange = () => {
  $("chapter").value = "0";
  filter();
};
$("chapter").onchange = () => {
  $("filter").value = "-1";
  filter();
};
function reset() {
  $("q").value = "";
  $("filter").value = "-1";
  $("chapter").value = "0";
  filter();
  edge(
    data.edges.findIndex((e) => e.a === 3 && e.b === 6),
    false,
  );
}
$("reset").onclick = reset;
reset();

const proofPanel = $("panel");
function proofPath(a, b) {
  if (a === b) return [];
  const queue = [[a, []]],
    visited = new Set([a]);
  for (const [n, path] of queue) {
    for (const [k, e] of data.edges.entries()) {
      if (e.a !== n || visited.has(e.b)) continue;
      if (e.b === b) return [...path, k];
      visited.add(e.b);
      queue.push([e.b, [...path, k]]);
    }
  }
  return [];
}
let current = 2,
  selectedConcept = null,
  mode = "concept";
const colors = ["#91d7bc", "#93cfea", "#f2bc83", "#c6b3ef"];
const topics = [
  "Consensus and timing",
  "Symmetry and graphs",
  "Execution and communication",
  "Memory and resources",
];
const topicIndex = [0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 0, 2];
function block(key) {
  const [name, ids, tip] = concepts[key];
  const chapters = [...new Set(ids.map((i) => N(i).ch))].map(pad).join(" · ");
  return (
    '<button class="concept" data-key="' +
    key +
    '"><small>CH ' +
    chapters +
    "</small><strong>" +
    name +
    "</strong><span>" +
    tip +
    "</span></button>"
  );
}
function connector(k, label) {
  return (
    '<button class="relation" data-rel="' +
    k +
    '" aria-label="' +
    explanations[k][0] +
    '"><span>' +
    label +
    "</span><i></i></button>"
  );
}
$("routes").innerHTML = routes
  .map(
    ([title, a, l, b, r, c], i) =>
      '<section class="route" style="--accent:' +
      colors[topicIndex[i]] +
      '"><h3>' +
      title +
      '</h3><div class="flow">' +
      block(a) +
      connector(i * 2, l) +
      block(b) +
      connector(i * 2 + 1, r) +
      block(c) +
      "</div></section>",
  )
  .join("");
const cp = $("conceptPanel");
function fill(body, pop) {
  cp.innerHTML =
    '<button class="mini dismiss" onclick="this.parentElement.classList.remove(\'pop\')">Close ↓</button>' +
    body;
  cp.classList.toggle("pop", pop);
  cp.scrollTop = 0;
}
function theoremButton(id) {
  return (
    '<button class="way" data-theorem="' +
    id +
    '">' +
    N(id).label +
    "<span>CH " +
    pad(N(id).ch) +
    " ↗</span></button>"
  );
}
function highlight() {
  document
    .querySelectorAll(".relation")
    .forEach((el) =>
      el.setAttribute("aria-pressed", String(!selectedConcept && +el.dataset.rel === current)),
    );
  document
    .querySelectorAll(".concept")
    .forEach((el) => el.setAttribute("aria-pressed", String(el.dataset.key === selectedConcept)));
}
function relation(k, pop = true) {
  current = k;
  selectedConcept = null;
  highlight();
  const [title, change, why, a, b] = explanations[k],
    r = routes[Math.floor(k / 2)],
    pos = k % 2 ? 3 : 1;
  const path = proofPath(a, b),
    back = proofPath(b, a),
    steps = path.length ? path : back;
  const direction = path.length ? [a, b] : [b, a];
  const connection = steps.length
    ? "<p>" +
      N(direction[0]).label +
      " → " +
      N(direction[1]).label +
      "</p>" +
      steps
        .map(
          (i) =>
            '<button class="way" data-path="' +
            i +
            '">' +
            N(data.edges[i].a).label +
            " → " +
            N(data.edges[i].b).label +
            "<span>Trace ↗</span></button>",
        )
        .join("")
    : '<p class="hint">No Lean body-reference path connects these two theorems. This link compares their mathematical ideas.</p>';
  fill(
    '<div class="eyebrow">CONNECTION / ' +
      r[pos + 1] +
      "</div><h2>" +
      title +
      '</h2><div class="pair">' +
      concepts[r[pos]][0] +
      " → " +
      concepts[r[pos + 2]][0] +
      "</div><h3>What changes</h3><p>" +
      change +
      "</p><h3>Why it matters</h3><p>" +
      why +
      "</p><hr><h3>Compare the Lean theorems</h3>" +
      theoremButton(a) +
      theoremButton(b) +
      "<h3>Proof dependencies</h3>" +
      connection +
      '<button class="way next" data-next="' +
      ((k + 1) % explanations.length) +
      '">Next connection<span>→</span></button>',
    pop,
  );
}
function concept(key, pop = true) {
  selectedConcept = key;
  highlight();
  const [title, ids, text] = concepts[key];
  const related = explanations
    .map(([heading], k) => {
      const r = routes[Math.floor(k / 2)],
        pos = k % 2 ? 3 : 1;
      return key === r[pos] || key === r[pos + 2]
        ? '<button class="way" data-next="' + k + '">' + heading + "<span>→</span></button>"
        : "";
    })
    .join("");
  fill(
    '<div class="eyebrow">CONCEPT / ' +
      ids.length +
      (ids.length === 1 ? " theorem" : " theorems") +
      "</div><h2>" +
      title +
      "</h2><p>" +
      text +
      "</p><h3>Related questions</h3>" +
      related +
      "<h3>Open a Lean proof</h3>" +
      ids.map(theoremButton).join(""),
    pop,
  );
}
function openConceptEdge(k) {
  $("topicFilter").value = "-1";
  $("conceptSearch").value = "";
  filterConcepts();
  relation(k);
  document.querySelector('[data-rel="' + k + '"]').scrollIntoView({ block: "center" });
}
function filterConcepts() {
  const term = $("conceptSearch").value.trim().toLowerCase(),
    topic = +$("topicFilter").value;
  let count = 0;
  document.querySelectorAll(".route").forEach((row, i) => {
    const r = routes[i],
      hay = [
        r.join(" "),
        ...explanations.slice(2 * i, 2 * i + 2).flat(),
        ...[r[1], r[3], r[5]].map((key) => {
          const [title, ids, tip] = concepts[key];
          return [title, tip, ...ids.map((id) => N(id).name + " " + N(id).label)].join(" ");
        }),
      ]
        .join(" ")
        .toLowerCase();
    row.hidden = !(hay.includes(term) && (topic < 0 || topicIndex[i] === topic));
    if (!row.hidden) count++;
  });
  $("matches").textContent = count
    ? count + (count === 1 ? " question" : " questions")
    : "No matches. Try another filter.";
  const first = document.querySelector(".route:not([hidden]) .relation");
  if (first) relation(+first.dataset.rel, false);
  else fill("<p>Try FLP, timing, exclusion or snapshots.</p>", false);
}
function switchMode(next) {
  mode = next;
  const useConcept = next === "concept";
  $("proofView").hidden = useConcept;
  $("conceptView").hidden = !useConcept;
  $("conceptTab").setAttribute("aria-pressed", String(useConcept));
  $("proofTab").setAttribute("aria-pressed", String(!useConcept));
  $("subject").textContent = useConcept ? "Concepts" : "Proofs";
  $("instructions").textContent = useConcept
    ? "Choose an arrow to compare assumptions and conclusions."
    : "Select a theorem or follow a numbered arrow to open its Lean proof path.";
  const stats = useConcept
    ? [
        [routes.length, "Questions"],
        [explanations.length, "Connections"],
        [data.nodes.length, "Theorems"],
      ]
    : [
        [new Set(data.nodes.map((n) => n.ch)).size, "Chapters"],
        [data.reach + " → " + data.edges.length, "Path reduction"],
        [Object.keys(data.refs).length - data.nodes.length, "Helpers"],
      ];
  $("stats").innerHTML = stats
    .map(([value, label]) => "<div><b>" + value + "</b><span>" + label + "</span></div>")
    .join("");
  cp.classList.remove("pop");
  proofPanel.classList.remove("pop");
  window.scrollTo(0, 0);
}
function openProof(id, path, pop = true) {
  switchMode("proof");
  reset();
  if (path != null) {
    edge(path, pop);
    id = data.edges[path].b;
  } else pick(id, pop);
  const target = document.querySelector(
    path != null ? '[data-edge="' + path + '"]' : '[data-id="' + id + '"]',
  );
  target.scrollIntoView({ block: "center", inline: "center" });
}
$("routes").onclick = (e) => {
  const el = e.target.closest("button");
  if (!el) return;
  if (el.dataset.key) concept(el.dataset.key);
  else relation(+el.dataset.rel);
};
cp.onclick = (e) => {
  const el = e.target.closest("button");
  if (!el) return;
  if (el.dataset.next != null) openConceptEdge(+el.dataset.next);
  if (el.dataset.theorem) openProof(+el.dataset.theorem);
  if (el.dataset.path != null) openProof(null, +el.dataset.path);
};
$("conceptTab").onclick = () => {
  if (mode === "concept") return;
  const chosen = document.querySelectorAll(".node.on");
  const previous = current;
  switchMode("concept");
  if (!document.querySelector(".route:not([hidden])")) {
    $("conceptSearch").value = "";
    $("topicFilter").value = "-1";
    filterConcepts();
  }
  if (chosen.length === 1) {
    const id = +chosen[0].dataset.id;
    const key = Object.keys(concepts).find((key) => concepts[key][1].includes(id));
    if (!selectedConcept && explanations[previous].slice(3).includes(id)) {
      relation(previous, false);
    } else {
      $("conceptSearch").value = "";
      $("topicFilter").value = "-1";
      filterConcepts();
      concept(key, false);
    }
  }
  const el = document.querySelector("#routes .route:not([hidden]) [aria-pressed=true]");
  if (el) el.scrollIntoView({ block: "center" });
};
$("proofTab").onclick = () => {
  if (mode === "proof") return;
  const id = selectedConcept ? concepts[selectedConcept][1][0] : explanations[current][4];
  openProof(id, null, false);
};
$("conceptSearch").oninput = filterConcepts;
topics.forEach((t, i) => $("topicFilter").add(new Option(t, i)));
$("topicFilter").onchange = filterConcepts;
$("clearConcept").onclick = () => {
  $("topicFilter").value = "-1";
  $("conceptSearch").value = "";
  filterConcepts();
  relation(2, false);
};
switchMode("concept");
filterConcepts();
relation(2, false);
