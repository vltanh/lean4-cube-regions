"use strict";

const { planes, shells, regions, section, dot, cross, add, scale } = Escher;
const $ = selector => document.querySelector(selector);
const scene = $("#scene");
const ctx = scene.getContext("2d");
const stage = $("#stage");
const names = ["X", "Y", "Z"];
const inks = ["#008474", "#e45021", "#6352ce"];
const labelInks = ["#00776a", "#c64019", "#5848ba"];
const pigments = ["#0dc9ae", "#ff7742", "#9380fa"];
const degrees = Math.PI / 180;
const home = { azimuth: -49 * degrees, elevation: 26 * degrees, zoom: 1 };
const introduction = $("#description").textContent;
const camera = { ...home };
const visible = [true, true, true];
let mode = "cubes";
let filter = 0;
let selected = null;
const sections = new Map();
let hits = [];
let spinning = false;
let separation = 0;
let width, height;

function frame(azimuth, elevation) {
  const right = [-Math.sin(azimuth), Math.cos(azimuth), 0];
  const view = [Math.cos(azimuth) * Math.cos(elevation),
    Math.sin(azimuth) * Math.cos(elevation), Math.sin(elevation)];
  const up = cross(view, right);
  return { view, project: p => [dot(p, right), -dot(p, up)] };
}

function pathOf(points, project) {
  const path = new Path2D();
  for (const p of points) path.lineTo(...project(p));
  path.closePath();
  return path;
}

function mix(color, light) {
  const value = parseInt(color.slice(1), 16);
  const channels = [16, 8, 0].map(shift => (value >> shift) & 255);
  return 'rgb(' + channels.map(c => Math.round(c + ((light < 0 ? 0 : 255) - c) * Math.abs(light))) + ')';
}

function pigment(region) {
  const [a, b, c] = region.cubes;
  if (c !== undefined) return "#556883";
  if (b !== undefined) return ["#dda634", "#5194dd", "#ea6384"][a + b - 1];
  return pigments[a];
}

// Orthographic rays cross each supporting plane at most once. Each crossing
// adds an agreement with the camera's signs, giving a back-to-front order.
// Translating each piece by k times its center preserves the separating
// planes with their offsets multiplied by (1 + k).
function ordered(view) {
  const front = planes.map(({ n }) => dot(n, view) > 0);
  const rank = region => region.outside.reduce((s, sign, i) => s + (front[i] === sign), 0);
  return { front, pieces: regions.map(region => ({ region, rank: rank(region) }))
    .sort((a, b) => a.rank - b.rank) };
}

function drawShells(context, basis, size, enabled, opacity, miniature = false) {
  const { view, project } = basis;
  const { front, pieces } = ordered(view);
  const faces = [];
  if (enabled.filter(Boolean).length === 1) {
    for (const face of shells[enabled.indexOf(true)]) {
      faces.push({ ...face, depth: Number(front[face.i]) });
    }
  } else {
    for (const { region, rank } of pieces) {
      for (const face of region.faces) {
        if (region.outside[face.i] || !enabled[planes[face.i].axis]) continue;
        faces.push({ ...face, depth: rank + (front[face.i] ? .5 : -.5) });
      }
    }
  }
  faces.sort((a, b) => a.depth - b.depth);
  const stroke = miniature ? 1.4 : Math.min(3.3, Math.max(1.8, size * .015));
  const shades = planes.map(({ axis, n }, i) => {
    const [x, y] = project(n);
    const light = -.12 * x - .18 * y;
    const gradient = context.createLinearGradient(-.8, -1.45, .65, 1.25);
    gradient.addColorStop(0, mix(pigments[axis], .48 + light));
    gradient.addColorStop(.6, mix(pigments[axis], light));
    gradient.addColorStop(1, mix(pigments[axis], light - .06));
    return { gradient, alpha: opacity * (front[i] ? 1 : .3) };
  });

  for (const { polygon, i, rim } of faces) {
    const axis = planes[i].axis;
    const { gradient, alpha } = shades[i];
    if (alpha) {
      const path = pathOf(polygon, project);
      context.globalAlpha = alpha;
      context.fillStyle = gradient;
      context.fill(path);
      context.strokeStyle = gradient;
      context.lineWidth = .36 / size;
      context.stroke(path);
    }
    context.strokeStyle = inks[axis];
    context.globalAlpha = front[i] ? 1 : .60;
    context.lineWidth = stroke * (front[i] ? 1 : .52) / size;
    for (const [p, q] of rim) {
      context.beginPath();
      context.moveTo(...project(p));
      context.lineTo(...project(q));
      context.stroke();
    }
  }
  context.globalAlpha = 1;
}

function drawRegions(basis, size) {
  const { view, project } = basis;
  const { front, pieces } = ordered(view);
  // Keep a selected region visible even through the surrounding pieces.
  if (selected) pieces.sort((a, b) => Number(a.region === selected) - Number(b.region === selected));
  for (const { region } of pieces) {
    if (filter && region.cubes.length !== filter) continue;
    const offset = scale(region.center, separation);
    const position = p => project(add(p, offset));
    const color = pigment(region);
    const muted = selected && selected !== region;
    ctx.globalAlpha = muted ? .1 : 1;
    for (const { i, polygon } of region.faces) {
      if (region.outside[i] === front[i]) continue;
      const path = pathOf(polygon, position);
      const normal = scale(planes[i].n, region.outside[i] ? -1 : 1);
      const [x, y] = project(normal);
      ctx.fillStyle = mix(color, .08 - .32 * y - .16 * x);
      ctx.fill(path);
      ctx.strokeStyle = mix(color, -.45);
      ctx.lineWidth = (region === selected ? 2 : 1) / size;
      ctx.stroke(path);
      hits.push({ path, region });
    }
    if (selected === region) {
      ctx.beginPath();
      ctx.arc(...position(region.witness), 4 / size, 0, 2 * Math.PI);
      ctx.fillStyle = "#192536";
      ctx.fill();
      ctx.lineWidth = 2 / size;
      ctx.strokeStyle = "white";
      ctx.stroke();
    }
  }
  ctx.globalAlpha = 1;
}

function drawSlice(size) {
  const project = ([x, y]) => [x, -y];
  if (sections.size === 0) {
    // At z = ±1 the plane meets the compound only on the boundary of cube Z.
    const direction = Math.sign($("#height").value);
    const face = shells[2].find(({ i }) => planes[i].n[2] === direction);
    const path = pathOf(face.polygon, project);
    ctx.strokeStyle = inks[2];
    ctx.fillStyle = labelInks[2];
    ctx.lineWidth = 2 / size;
    ctx.stroke(path);
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.font = "600 " + 15 / size + "px sans-serif";
    ctx.fillText("Cube Z face", 0, 0);
    return;
  }
  for (const [region, polygon] of sections) {
    if (filter && region.cubes.length !== filter) continue;
    const path = pathOf(polygon, project);
    const color = pigment(region);
    ctx.fillStyle = mix(color, .25);
    ctx.globalAlpha = !selected || selected === region ? 1 : .23;
    ctx.fill(path);
    ctx.strokeStyle = mix(color, -.35);
    ctx.lineWidth = (region === selected ? 3 : 1.5) / size;
    ctx.stroke(path);
    hits.push({ path, region });
  }
  ctx.globalAlpha = 1;
}

function drawAxes({ view, project }) {
  const c = $("#axes").getContext("2d");
  const radius = c.canvas.clientWidth / 2;
  const ratio = c.canvas.width / (2 * radius);
  const length = radius - 21;
  c.setTransform(ratio, 0, 0, ratio, c.canvas.width / 2, c.canvas.height / 2);
  c.clearRect(-radius, -radius, radius * 2, radius * 2);
  c.textAlign = "center";
  c.textBaseline = "middle";
  c.font = "600 13px sans-serif";
  const labels = [];
  const axes = names.map((name, i) => ({ i, name, vec: names.map((_, j) => Number(i === j)) }));
  axes.sort((a, b) => dot(a.vec, view) - dot(b.vec, view));
  for (const { i, name, vec } of axes) {
    const [x, y] = project(vec);
    const distance = Math.hypot(x, y);
    if (distance < .15) continue;
    c.strokeStyle = c.fillStyle = inks[i];
    c.beginPath();
    c.moveTo(0, 0);
    c.lineTo(x * length, y * length);
    c.lineWidth = 2;
    c.stroke();
    c.beginPath();
    c.arc(x * length, y * length, 2.8, 0, Math.PI * 2);
    c.fill();
    // Place labels beyond the tips, even when an axis points at the camera.
    const reach = length + 12 / distance;
    const label = { i, name, x: x * reach, y: y * reach };
    for (const other of labels) {
      if (Math.hypot(label.x - other.x, label.y - other.y) < 14) {
        const sign = x * other.y > y * other.x ? 1 : -1;
        const dx = sign * 7 * y / distance;
        const dy = -sign * 7 * x / distance;
        label.x += dx;
        label.y += dy;
        other.x -= dx;
        other.y -= dy;
      }
    }
    labels.push(label);
  }
  for (const { i, name, x, y } of labels) {
    c.fillStyle = labelInks[i];
    c.strokeStyle = "#f7f9fb";
    c.lineWidth = 3;
    c.strokeText(name, x, y);
    c.fillText(name, x, y);
  }
  c.beginPath();
  c.arc(0, 0, 3.5, 0, Math.PI * 2);
  c.fillStyle = "#455461";
  c.fill();
}

function render() {
  const slice = mode === "slice";
  const basis = slice ? frame(-Math.PI / 2, Math.PI / 2) : frame(camera.azimuth, camera.elevation);
  const room = Math.max(1, Math.min(width * .87, height - (width < 560 ? 130 : 176)));
  const radius = slice ? 1.52 : Math.sqrt(3) + 1.35 * separation;
  const size = room / (2 * radius) * camera.zoom;
  ctx.setTransform(scene.width / width, 0, 0, scene.height / height, 0, 0);
  ctx.clearRect(0, 0, width, height);
  ctx.translate(width / 2, height / 2);
  ctx.scale(size, size);
  if (selected && camera.zoom > 1) {
    const [x, y] = basis.project(selected.center);
    const shift = (1 / camera.zoom - 1) * (1 + separation);
    ctx.translate(x * shift, y * shift);
  }
  ctx.lineJoin = "round";
  ctx.lineCap = "round";
  hits = [];
  if (mode === "cubes") drawShells(ctx, basis, size, visible, $("#opacity").value / 100);
  if (mode === "regions") drawRegions(basis, size);
  if (slice) drawSlice(size);
  drawAxes(basis);
}

function resize() {
  width = stage.clientWidth;
  height = stage.clientHeight;
  const ratio = Math.min(window.devicePixelRatio, 3);
  scene.width = Math.round(width * ratio);
  scene.height = Math.round(height * ratio);
  render();
}

function icon(button, id) {
  button.querySelector("use").setAttribute("href", "#" + id);
}

for (const [axis, name] of names.entries()) {
  const button = document.createElement("button");
  button.innerHTML = '<canvas width="138" height="138" aria-hidden="true"></canvas>Cube ' +
    name + '<svg aria-hidden="true"><use href="#eye"/></svg>';
  button.setAttribute("aria-pressed", "true");
  button.title = "Rotated 45° about the " + name.toLowerCase() + "-axis";
  const c = button.querySelector("canvas").getContext("2d");
  c.setTransform(36, 0, 0, 36, 69, 69);
  c.lineJoin = c.lineCap = "round";
  drawShells(c, frame(home.azimuth, home.elevation), 12, names.map((_, i) => axis === i), .64, true);
  button.onclick = () => {
    visible[axis] = !visible[axis];
    button.setAttribute("aria-pressed", visible[axis]);
    icon(button, visible[axis] ? "eye" : "hidden");
    update();
  };
  $("#cube-list").append(button);
}

const groups = ["Inside one cube", "Inside two cubes", "Inside all three"].map((label, index) => {
  const button = document.createElement("button");
  const circles = [[[16,12]], [[11,12],[21,12]], [[11,16],[21,16],[16,8]]];
  const shapes = circles[index].map(([x,y], i) =>
    '<circle cx="' + x + '" cy="' + y + '" r="6.4" fill="' + pigments[i] +
    '" fill-opacity=".24" stroke="' + inks[i] + '" stroke-width="1.4"/>');
  button.innerHTML = '<svg viewBox="0 0 32 24" class="group-icon" aria-hidden="true">' +
    shapes.join("") + '</svg>' + label + '<strong></strong><svg class="arrow"><use href="#next"/></svg>';
  button.onclick = () => {
    const group = filter === index + 1 ? 0 : index + 1;
    changeMode(mode === "cubes" ? "regions" : mode, group);
  };
  $("#groups").append(button);
  return button;
});

function population() {
  return mode === "slice" ? [...sections.keys()] : regions;
}

function available() {
  return population().filter(r => !filter || r.cubes.length === filter);
}

function inspect(region) {
  selected = region;
  const choices = available();
  $("#inspector-title").textContent = selected ?
    'Region ' + (choices.indexOf(selected) + 1) + ' of ' + choices.length : "Inspect a region";
  $("#clear").hidden = !selected;
  $("#previous").disabled = $("#next-region").disabled = !choices.length || (choices.length === 1 && !!selected);
  if (selected) {
    const cubes = region.cubes.map(i => names[i]).join(", ");
    $("#details").innerHTML = '<dl><dt>Inside</dt><dd>' + cubes +
      '</dd><dt>Witness (x, y, z)</dt><dd>(' + region.witness.join(", ") + ')</dd></dl>';
  } else {
    $("#details").innerHTML = "<p>Select a piece or use the arrows to see a point inside it.</p>";
  }
  render();
}

function step(direction) {
  const choices = available();
  const index = selected ? choices.indexOf(selected) : (direction > 0 ? -1 : 0);
  inspect(choices[(index + direction + choices.length) % choices.length]);
}

function update() {
  const cubes = mode === "cubes";
  const slice = mode === "slice";
  const empty = visible.every(v => !v);
  const partial = visible.some(v => !v);
  const boundary = slice && sections.size === 0;
  if (cubes) {
    $("#description").textContent = empty ? "All shells are hidden. Select a cube below to show it." : introduction;
  } else if (slice) {
    $("#description").textContent = boundary ?
      "The plane lies on a face of cube Z. It touches the regions without entering them." :
      "Look down the z-axis. Move the plane to see which regions it cuts through.";
  } else {
    $("#description").textContent = "Move the regions apart to see how they fit together. Pick a piece to inspect it.";
  }
  $("#shells").hidden = $("#separate").hidden = !cubes;
  $("#spacing").hidden = mode !== "regions";
  $("#slicing").hidden = !slice;
  $("#inspector").hidden = cubes || boundary;
  $("#spin").hidden = slice;
  $("#all").hidden = !filter;
  $("#count-title").textContent = slice ? "Regions in slice" :
    cubes && partial ? "Regions in full compound" : "Bounded regions";
  $("#count").textContent = population().length;
  for (const [i, button] of groups.entries()) {
    const count = population().filter(r => r.cubes.length === i + 1).length;
    button.querySelector("strong").textContent = count;
    button.disabled = !count;
    button.setAttribute("aria-pressed", filter === i + 1);
  }
  for (const input of document.querySelectorAll("input")) {
    const pct = (input.value - input.min) / (input.max - input.min) * 100;
    input.style.setProperty("--fill", pct + "%");
    const value = input.id === "height" ? "z = " + (input.value / 100).toFixed(2) : input.value + "%";
    $("#" + input.id + "-value").value = value;
    input.setAttribute("aria-valuetext", value);
  }
  inspect(selected);
}

function sliceAtHeight() {
  sections.clear();
  for (const region of regions) {
    const polygon = section(region, $("#height").value / 100);
    if (polygon.length) sections.set(region, polygon);
  }
  if (!available().length) filter = 0;
  if (!sections.has(selected)) selected = null;
  update();
}

let transition;
function changeMode(next, group = 0) {
  const animate = mode !== "regions" && next === "regions" &&
    !matchMedia("(prefers-reduced-motion: reduce)").matches;
  mode = next;
  $("aside").scrollTop = 0;
  if (stage.getBoundingClientRect().top < 0) stage.scrollIntoView();
  filter = group;
  selected = null;
  for (const button of document.querySelectorAll("[data-mode]")) {
    button.setAttribute("aria-pressed", mode === button.dataset.mode);
  }
  cancelAnimationFrame(transition);
  separation = 0;
  if (mode === "slice") {
    spin(false);
    sliceAtHeight();
    return;
  }
  if (mode === "regions") {
    const target = $("#distance").value / 45;
    if (animate) {
      const start = performance.now();
      const move = time => {
        const t = Math.min(1, (time - start) / 500);
        separation = target * (1 - (1 - t) ** 3);
        render();
        if (t < 1) transition = requestAnimationFrame(move);
      };
      transition = requestAnimationFrame(move);
    } else separation = target;
  }
  update();
}

let animation;
function spin(active) {
  spinning = active;
  $("#spin").setAttribute("aria-pressed", active);
  icon($("#spin"), active ? "pause" : "play");
  cancelAnimationFrame(animation);
  if (!active) return;
  let previous = performance.now();
  function turn(time) {
    camera.azimuth -= Math.min(80, time - previous) * .00032;
    previous = time;
    render();
    animation = requestAnimationFrame(turn);
  }
  animation = requestAnimationFrame(turn);
}

function zoom(value) {
  camera.zoom = Math.max(.4, Math.min(3, value));
  $("#zoom").value = Math.round(camera.zoom * 100) + "%";
  $("#zoom-out").disabled = camera.zoom <= .4;
  $("#zoom-in").disabled = camera.zoom >= 3;
  render();
}

function rotate(dx, dy) {
  spin(false);
  camera.azimuth -= dx;
  camera.elevation = Math.max(-Math.PI / 2, Math.min(Math.PI / 2, camera.elevation + dy));
  render();
}

function expand(active) {
  stage.classList.toggle("expanded", active);
  const button = $("#expand-view");
  button.title = active ? "Exit expanded view" : "Expand view";
  button.setAttribute("aria-label", button.title);
  icon(button, active ? "contract" : "expand");
  $("aside").inert = $("header").inert = active;
  document.body.style.overflow = active ? "hidden" : "";
}

const pointers = new Map();
const span = () => {
  const [a, b] = pointers.values();
  return Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY);
};
let tap;
scene.onpointerdown = event => {
  if (event.button !== 0) return;
  scene.setPointerCapture(event.pointerId);
  pointers.set(event.pointerId, event);
  tap = pointers.size === 1 ? event : null;
};
scene.onpointermove = event => {
  const previous = pointers.get(event.pointerId);
  if (!previous) return;
  const oldSpan = pointers.size === 2 ? span() : 0;
  pointers.set(event.pointerId, event);
  if (oldSpan) {
    zoom(camera.zoom * span() / oldSpan);
  } else if (pointers.size === 1) {
    if (tap && Math.hypot(tap.clientX - event.clientX, tap.clientY - event.clientY) < 4) return;
    tap = null;
    if (mode !== "slice") rotate((event.clientX - previous.clientX) * .009,
      (event.clientY - previous.clientY) * .009);
  }
};
scene.onpointerup = event => {
  pointers.delete(event.pointerId);
  if (!tap || mode === "cubes") return;
  const rect = scene.getBoundingClientRect();
  const x = (event.clientX - rect.left) * scene.width / width;
  const y = (event.clientY - rect.top) * scene.height / height;
  const hit = hits.findLast(({ path }) => ctx.isPointInPath(path, x, y));
  inspect(hit && hit.region !== selected ? hit.region : null);
};
scene.onlostpointercapture = event => pointers.delete(event.pointerId);
scene.onwheel = event => {
  event.preventDefault();
  zoom(camera.zoom * Math.exp(-Math.sign(event.deltaY) * .1));
};
scene.onkeydown = event => {
  const keys = { ArrowLeft: [-1,0], ArrowRight: [1,0], ArrowUp: [0,-1], ArrowDown: [0,1] };
  if (keys[event.key] && mode !== "slice") {
    const [x, y] = keys[event.key];
    rotate(x * .1, y * .1);
  } else if (event.key === "+" || event.key === "=") zoom(camera.zoom + .1);
  else if (event.key === "-") zoom(camera.zoom - .1);
  else return;
  event.preventDefault();
};
document.addEventListener("keydown", event => {
  if (event.key === "Escape" && stage.classList.contains("expanded")) expand(false);
});

for (const button of document.querySelectorAll("[data-mode]")) {
  button.onclick = () => changeMode(button.dataset.mode);
}
$("#opacity").oninput = update;
$("#distance").oninput = () => {
  cancelAnimationFrame(transition);
  separation = $("#distance").value / 45;
  update();
};
$("#height").oninput = sliceAtHeight;
$("#center").onclick = () => {
  $("#height").value = 0;
  sliceAtHeight();
};
$("#separate").onclick = () => changeMode("regions");
$("#all").onclick = () => changeMode(mode);
$("#previous").onclick = () => step(-1);
$("#next-region").onclick = () => step(1);
$("#clear").onclick = () => inspect(null);
$("#spin").onclick = () => spin(!spinning);
$("#zoom-in").onclick = () => zoom(camera.zoom + .1);
$("#zoom-out").onclick = () => zoom(camera.zoom - .1);
$("#reset-view").onclick = () => {
  spin(false);
  Object.assign(camera, home);
  zoom(home.zoom);
};
$("#expand-view").onclick = () => expand(!stage.classList.contains("expanded"));
$("#help").onclick = () => $("dialog").showModal();

resize();
new ResizeObserver(resize).observe(stage);
update();
