// The solids and witness coordinates follow CubeRegions/Three/Escher/Sharpness.lean.
const Escher = (() => {
  const epsilon = 1e-8;
  const axes = [0, 1, 2];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = ([x, y, z], [u, v, w]) => [y*w - z*v, z*u - x*w, x*v - y*u];
  const scale = (v, k) => v.map(x => x * k);
  const add = (a, b) => a.map((x, i) => x + b[i]);
  const mean = points => scale(points.reduce(add), 1 / points.length);
  const rotate = (v, i) => axes.map(j => v[(j + 3 - i) % 3]);

  // Outward unit normals. Every supporting plane has equation n · p = 1.
  const d = Math.SQRT1_2;
  const directions = [[1,0,0], [-1,0,0], [0,d,d], [0,d,-d], [0,-d,d], [0,-d,-d]];
  const planes = axes.flatMap(axis => directions.map(n => ({ axis, n: rotate(n, axis) })));
  const onPlane = (p, plane) => Math.abs(dot(p, plane.n) - 1) < epsilon;

  // Intersect independent triples of supporting planes by Cramer's rule.
  const vertices = [];
  for (const [i, { n: a }] of planes.entries()) {
    for (let j = 0; j < i; j++) {
      const b = planes[j].n;
      for (let k = 0; k < j; k++) {
        const c = planes[k].n;
        const det = dot(a, cross(b, c));
        if (Math.abs(det) < epsilon) continue;
        const p = scale(add(add(cross(b, c), cross(c, a)), cross(a, b)), 1 / det);
        if (!vertices.some(q => p.every((x, l) => Math.abs(x - q[l]) < epsilon))) {
          vertices.push(p);
        }
      }
    }
  }

  function cyclicOrder(points, n) {
    const center = mean(points);
    const u = cross(n, Math.abs(n[0]) < 0.9 ? [1,0,0] : [0,1,0]);
    const v = cross(n, u);
    const angle = p => Math.atan2(dot(p, v) - dot(center, v), dot(p, u) - dot(center, u));
    return points.sort((p, q) => angle(p) - angle(q));
  }

  function edges(points) {
    return points.map((p, i) => [p, points[(i + 1) % points.length]]);
  }

  // An isolated shell needs only the corners formed by its own planes.
  const shells = axes.map(axis => {
    const own = planes.filter(plane => plane.axis === axis);
    const corners = vertices.filter(p => own.filter(plane => onPlane(p, plane)).length === 3);
    return own.map(plane => {
      const polygon = cyclicOrder(corners.filter(p => onPlane(p, plane)), plane.n);
      return { i: planes.indexOf(plane), polygon, rim: edges(polygon) };
    });
  });

  function chamber(witness) {
    // Exact.lean identifies a region by the side of each plane containing its witness.
    const outside = planes.map(({ n }) => dot(witness, n) > 1);
    const cubes = axes.filter(axis => !planes.some((plane, i) => plane.axis === axis && outside[i]));
    const points = vertices.filter(p => planes.every(({ n }, i) =>
      outside[i] ? dot(p, n) >= 1 - epsilon : dot(p, n) <= 1 + epsilon));
    const faces = [];
    for (const [i, plane] of planes.entries()) {
      const polygon = points.filter(p => onPlane(p, plane));
      if (polygon.length < 3) continue;
      cyclicOrder(polygon, outside[i] ? scale(plane.n, -1) : plane.n);
      // Distinguish original cube edges from lines where different shells meet.
      const rim = edges(polygon).filter(([a, b]) => planes.some(other =>
        other !== plane && other.axis === plane.axis && onPlane(a, other) && onPlane(b, other)));
      faces.push({ i, polygon, rim });
    }
    const heights = points.map(p => p[2]);
    return { witness, cubes, outside, faces, center: mean(points),
      bottom: Math.min(...heights), top: Math.max(...heights) };
  }

  const samples = [[6,11,0], [6,0,11], [9,6,6], [11,0,0], [0,8,8]];
  const regions = [];
  for (const sample of samples) {
    for (const axis of axes) {
      const variants = rotate(sample, axis).reduce((points, value) =>
        points.flatMap(p => (value ? [value, -value] : [0]).map(x => [...p, x / 10])), [[]]);
      regions.push(...variants.map(chamber));
    }
  }
  regions.push(chamber([0, 0, 0]));

  // Intersect the open chamber with a horizontal plane, excluding tangent faces.
  function section(region, z) {
    if (z <= region.bottom + epsilon || z >= region.top - epsilon) return [];
    const points = [];
    for (const face of region.faces) {
      for (const [a, b] of edges(face.polygon)) {
        if (a[2] >= z - epsilon || b[2] < z - epsilon) continue;
        const t = (z - a[2]) / (b[2] - a[2]);
        points.push(add(scale(a, 1 - t), scale(b, t)));
      }
    }
    return points.length < 3 ? [] : cyclicOrder(points, [0,0,1]);
  }

  return { planes, shells, regions, section, dot, scale, add, cross };
})();
