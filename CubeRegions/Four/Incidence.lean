module

public import CubeRegions.Four.CertificateCircuits
meta import CubeRegions.Four.CertificateCircuits

/-! Exact face-incidence audit for the 183-region arrangement. It uses only the
integer facet rows of the four cubes. Each selected solid intersection contains
an open ball about the origin. Its vertices are the feasible intersections of
independent triples of selected supporting planes. The accompanying paper
derives the region count from the trace graphs and Euler characteristic. -/

@[expose] public section

namespace CubeRegions.Four.Incidence

open CubeRegions.Four.Certificate (Row Sample faces)

structure Vec where
  x : Int
  y : Int
  z : Int
  deriving Inhabited, BEq

def normal (a : Row) : Vec := ⟨a.x, a.y, a.z⟩

def cross (a b : Vec) : Vec :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def dot (a b : Vec) : Int := a.x * b.x + a.y * b.y + a.z * b.z

/-- Cramer's rule with a positive common denominator. -/
def meet (a b c : Row) : Option Sample :=
  let u := cross (normal b) (normal c)
  let v := cross (normal c) (normal a)
  let w := cross (normal a) (normal b)
  let d := dot (normal a) u
  if d == 0 then none
  else
    let s : Int := if d < 0 then -1 else 1
    some ⟨s * (a.offset * u.x + b.offset * v.x + c.offset * w.x),
          s * (a.offset * u.y + b.offset * v.y + c.offset * w.y),
          s * (a.offset * u.z + b.offset * v.z + c.offset * w.z), s * d⟩

def pairNormalsNonparallel : Bool := Id.run do
  let zero : Vec := ⟨0, 0, 0⟩
  for i in [:faces.size] do
    for j in [i + 1:faces.size] do
      if i / 6 != j / 6 && cross (normal faces[i]!) (normal faces[j]!) == zero then
        return false
  return true

/-- Bit fields record the cubes giving the defining triple, the cubes whose
closed inequalities fail, and the supporting planes on which the point lies. -/
structure Candidate where
  basisCubes : Nat
  outsideCubes : Nat
  activeFaces : Nat

def describe (p : Sample) (basis : Nat) : Candidate := Id.run do
  let mut outside := 0
  let mut active := 0
  for i in [:faces.size] do
    let f := faces[i]!
    let slack := f.offset * p.den - (f.x * p.x + f.y * p.y + f.z * p.z)
    if slack == 0 then active := active ||| (2 ^ i)
    if slack < 0 then outside := outside ||| (2 ^ (i / 6))
  return ⟨basis, outside, active⟩

def candidates : Array Candidate := Id.run do
  let mut points := #[]
  for i in [:faces.size] do
    for j in [i + 1:faces.size] do
      for k in [j + 1:faces.size] do
        if let some p := meet faces[i]! faces[j]! faces[k]! then
          let basis := (2 ^ (i / 6)) ||| (2 ^ (j / 6)) ||| (2 ^ (k / 6))
          points := points.push (describe p basis)
  return points

def faceBlock (i : Nat) : Nat := 63 * 2 ^ (6 * i)

def selectedFaces (mask : Nat) : Nat := Id.run do
  let mut out := 0
  for i in [:4] do
    if (mask &&& (2 ^ i)) != 0 then out := out ||| faceBlock i
  return out

def covers (active mask : Nat) : Bool := Id.run do
  for i in [:4] do
    if (mask &&& (2 ^ i)) != 0 && (active &&& faceBlock i) == 0 then return false
  return true

/-- Keep a feasible vertex if every selected cube supplies an active face.
Its active selected planes include an independent triple and hence determine
the point uniquely. Deduplicating these bit fields deduplicates the vertices. -/
def traceVertices (points : Array Candidate) (mask : Nat) : Array Nat := Id.run do
  let selected := selectedFaces mask
  let mut out := #[]
  for p in points do
    if (p.basisCubes &&& mask) == p.basisCubes && (p.outsideCubes &&& mask) == 0 then
      let active := p.activeFaces &&& selected
      if covers active mask && !out.contains active then out := out.push active
  return out

/-- For these subsets of at least two cubes, common active planes from every
selected cube include two independent planes by the nonparallel-normal check.
They therefore cut an edge whenever they contain two distinct solid vertices.
A union of component labels counts the components of the resulting trace. -/
def traceCounts (points : Array Candidate) (mask : Nat) : Nat × Nat × Nat := Id.run do
  let vertices := traceVertices points mask
  let mut labels := (List.range vertices.size).toArray
  let mut edges := 0
  for i in [:vertices.size] do
    for j in [i + 1:vertices.size] do
      if covers (vertices[i]! &&& vertices[j]!) mask then
        edges := edges + 1
        let a := labels[i]!
        let b := labels[j]!
        if a != b then labels := labels.map fun t => if t == b then a else t
  return (vertices.size, edges, labels.toList.eraseDups.length)

/-- Entries give the mask followed by vertex, edge and component counts. -/
def incidenceTable : List (Nat × Nat × Nat × Nat) :=
  let points := candidates
  [3, 5, 9, 6, 10, 12, 7, 11, 13, 14, 15].map fun mask =>
    (mask, traceCounts points mask)

/-- The reference census lists each subset mask, then its vertex, edge and
component counts. It is compared to the integer reconstruction at elaboration. -/
def expectedIncidences : List (Nat × Nat × Nat × Nat) := [
  (3, 8, 18, 1), (5, 8, 18, 1), (9, 8, 18, 1),
  (6, 14, 20, 1), (10, 14, 20, 1), (12, 14, 20, 1),
  (7, 32, 0, 32), (11, 32, 0, 32), (13, 32, 0, 32), (14, 32, 0, 32),
  (15, 0, 0, 0)]

-- Supplementary executable check. The fixed-triple theorem has its own
-- kernel certificates and does not import a proof from this computation.
#eval show IO Unit from do
  unless pairNormalsNonparallel do
    throw (IO.userError "Two signed face normals from different cubes are parallel")
  let counts := incidenceTable
  unless counts == expectedIncidences do
    throw (IO.userError s!"Four-cube trace incidence mismatch: {repr counts}")

end CubeRegions.Four.Incidence
