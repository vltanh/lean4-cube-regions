module

public import CubeRegions.Four.CertificateCircuits
public import CubeRegions.Four.CertificatePatches
import Mathlib.Tactic.FinCases

/-! Finite verification for the four-cube witness.

A row `r` represents the strict inequality `r.x * x + r.y * y + r.z * z <
r.offset`. Row `12*i + 2*f` is the inequality for the inside of face `f` of
cube `i`. Adding one reverses the inequality to express a strict violation.
Every check below uses integer arithmetic. -/

@[expose] public section

namespace CubeRegions.Four.Certificate

structure Quaternion where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving Inhabited

def quaternions : Array Quaternion :=
  #[⟨1, 0, 0, 0⟩, ⟨0, 5, 3, 2⟩, ⟨1, -4, -1, 1⟩, ⟨1, 1, -1, -4⟩]

def Quaternion.column (q : Quaternion) (j : Nat) : Row :=
  let w := q.w
  let x := q.x
  let y := q.y
  let z := q.z
  let d := w*w + x*x + y*y + z*z
  match j with
  | 0 => ⟨w*w + x*x - y*y - z*z, 2*(x*y + w*z), 2*(x*z - w*y), d⟩
  | 1 => ⟨2*(x*y - w*z), w*w - x*x + y*y - z*z, 2*(y*z + w*x), d⟩
  | _ => ⟨2*(x*z + w*y), 2*(y*z - w*x), w*w - x*x - y*y + z*z, d⟩

def Row.oppositeFace (r : Row) : Row := ⟨-r.x, -r.y, -r.z, r.offset⟩

def Row.reverse (r : Row) : Row := ⟨-r.x, -r.y, -r.z, -r.offset⟩

def Row.dot (r s : Row) : Int := r.x*s.x + r.y*s.y + r.z*s.z

def geometryOK : Bool :=
  quaternions.size == 4 && faces.size == 24 &&
    (List.range 4).all fun i =>
      let q := quaternions[i]?.getD default
      ((List.range 6).all fun f =>
        let a := q.column (f / 2)
        faces[6*i+f]?.getD default == (if f % 2 == 0 then a else a.oppositeFace)) &&
      (List.range 3).all fun j =>
        let a := q.column j
        decide (0 < a.offset) && (List.range 3).all fun k =>
          a.dot (q.column k) == (if j == k then a.offset*a.offset else 0)

def oriented (i : Nat) : Row :=
  let r := faces[i/2]?.getD default
  if i % 2 == 0 then r else r.reverse

def Row.addMultiple (s r : Row) (c : Int) : Row :=
  ⟨s.x + c*r.x, s.y + c*r.y, s.z + c*r.z, s.offset + c*r.offset⟩

/-- A positive combination of strict inequalities cannot have zero left-hand
side and nonpositive right-hand side. The support is checked at each use. -/
def circuitOK (i : Nat) : Bool :=
  let c := circuitAt i
  let total := c.foldl (fun (s : Row) term => s.addMultiple (oriented term.1) (Int.ofNat term.2))
    (⟨0, 0, 0, 0⟩ : Row)
  !c.isEmpty && (c.all fun term => decide (term.1 < 48) && decide (0 < term.2)) &&
    total.x == 0 && total.y == 0 && total.z == 0 && decide (total.offset ≤ 0)

def insideBit (m i : Nat) : Bool := (m / 2^i) % 2 == 1

def outsideBefore (m i : Nat) : Nat :=
  ((List.range i).filter fun j => !(insideBit m j)).length

def faceDigit (m p i : Nat) : Nat := (p / 6^(outsideBefore m i)) % 6

def patchCount (m : Nat) : Nat := 6^(outsideBefore m 4)

def patchRows (m p : Nat) : List Nat :=
  (List.range 4).flatMap fun i =>
    if insideBit m i then (List.range 6).map fun f => 12*i + 2*f
    else [12*i + 2*(faceDigit m p i) + 1]

def sampled (ids : List Nat) (s : Sample) : Bool :=
  decide (0 < s.den) && ids.all fun i =>
    let r := oriented i
    decide (r.x*s.x + r.y*s.y + r.z*s.z < r.offset*s.den)

def blocked (ids : List Nat) (c : Nat) : Bool :=
  decide (c < circuitCount) && (circuitAt c).all fun term => ids.contains term.1

/-- All neighbours with larger index, obtained by increasing precisely one
exterior-face digit. All other exterior digits and the inside mask stay fixed. -/
def laterNeighbours (m p : Nat) : List Nat :=
  (List.range 4).flatMap fun i =>
    if insideBit m i then []
    else
      let f := faceDigit m p i
      let step := 6^(outsideBefore m i)
      (List.range (5-f)).map fun k => p + (k+1)*step

def labelAt (d : MaskData) (p : Nat) : Nat :=
  (d.patches[p]?.getD (.empty 0)).label

def cutOK (m : Nat) (d : MaskData) (e : Cut) : Bool :=
  decide (e.right < d.patches.size) && (laterNeighbours m e.left).contains e.right &&
  labelAt d e.left != 0 && labelAt d e.right != 0 &&
  labelAt d e.left != labelAt d e.right &&
  blocked (patchRows m e.left ++ patchRows m e.right) e.circuit

def joinOK (m : Nat) (d : MaskData) (e : Join) : Bool :=
  decide (e.right < d.patches.size) && (laterNeighbours m e.left).contains e.right &&
  labelAt d e.left != 0 && labelAt d e.left == labelAt d e.right &&
  sampled (patchRows m e.left ++ patchRows m e.right) e.sample

/-- Every pair of adjacent occupied patches either has a certified overlap
(same label) or has a certified disjoint intersection (different labels). -/
def neighboursOK (m p label : Nat) (d : MaskData) : Bool :=
  (laterNeighbours m p).all fun q =>
    let other := labelAt d q
    if other == 0 then true
    else if label == other then d.joins.any fun e => e.left == p && e.right == q
    else d.cuts.any fun e => e.left == p && e.right == q

/-- In this particular certificate each non-root patch is directly joined to
its root. This suffices for connectedness of every label class. -/
def reachesRoot (d : MaskData) (p root : Nat) : Bool :=
  p == root || d.joins.any fun e =>
    (e.left == p && e.right == root) || (e.left == root && e.right == p)

def patchOK (m first p : Nat) (d : MaskData) : Bool :=
  match d.patches[p]? with
  | none => false
  | some (.empty c) => blocked (patchRows m p) c
  | some (.occupied k s) =>
    decide (first ≤ k) && decide (k < first + d.roots.size) &&
    sampled (patchRows m p) s && neighboursOK m p k d &&
    match d.roots[k-first]? with
    | none => false
    | some root => reachesRoot d p root

def maskOK (m first : Nat) (d : MaskData) : Bool :=
  d.patches.size == patchCount m &&
    ((List.range d.roots.size).all fun j =>
      match d.roots[j]? with
      | none => false
      | some root => labelAt d root == first + j) &&
    d.cuts.all (cutOK m d) && d.joins.all (joinOK m d) &&
    (List.range d.patches.size).all fun p => patchOK m first p d

/-- The first label of mask `m` is one past the number of roots in earlier
masks. Labels are globally consecutive even when masks have different sizes. -/
def firstLabel (m : Nat) : Nat :=
  1 + ((List.range (m-1)).foldl (fun n i => n + (maskTable[i]?.getD default).roots.size) 0)

def checkMask (m : Nat) : Bool :=
  match maskTable[m-1]? with
  | none => false
  | some d => maskOK m (firstLabel m) d

def countAtDepth (depth : Nat) : Nat :=
  (List.range 15).foldl (fun n i =>
    if 4 - outsideBefore (i+1) 4 == depth then n + (maskTable[i]?.getD default).roots.size
    else n) 0

/-- Size of a fixed batch of sparse arithmetic checks. A separate theorem for
each batch limits the size of individual kernel reductions. -/
def checkCircuitBatch (b : Nat) : Bool :=
  (List.range (min 32 (circuitCount - 32*b))).all fun i => circuitOK (32*b+i)

def circuitAudit : Bool := (List.range 16).all checkCircuitBatch

def patchAudit : Bool := (List.range 15).all fun i => checkMask (i+1)

def totalsOK : Bool :=
  maskTable.size == 15 && firstLabel 16 == 184 &&
    ([1, 2, 3, 4].map countAtDepth) == [92, 66, 24, 1]

/-- The executable audit verifies all integer witnesses, incompatible
intersections, the roots of every label, and the component totals by depth. -/
def audit : Bool :=
  geometryOK && circuitCount == 505 && circuitAudit && patchAudit && totalsOK

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem circuitBatch_passes (b : Fin 16) : checkCircuitBatch b.val = true := by
  fin_cases b <;> decide +kernel

private theorem mask_passes (i : Fin 15) : checkMask (i.val + 1) = true := by
  fin_cases i <;> decide +kernel

theorem circuitAudit_passes : circuitAudit = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact circuitBatch_passes ⟨i, List.mem_range.mp hi⟩

theorem patchAudit_passes : patchAudit = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact mask_passes ⟨i, List.mem_range.mp hi⟩

theorem geometry_passes : geometryOK = true := by decide +kernel

theorem totals_pass : totalsOK = true := by decide +kernel

/-- Formal target of the finite audit. The proof uses the ordinary kernel
decision procedure; no compiled evaluator or external oracle supplies a proof. -/
theorem audit_passes : audit = true := by
  simp [audit, geometry_passes, circuitCount, circuitAudit_passes,
    patchAudit_passes, totals_pass]

end CubeRegions.Four.Certificate
