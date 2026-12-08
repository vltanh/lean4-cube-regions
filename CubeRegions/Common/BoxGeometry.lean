module

public import CubeRegions.Common.Polyhedron

/-! Local coordinates, vertices and closed edges of a box in three-space. -/

@[expose] public section

namespace CubeRegions.Elementary

abbrev Corner := Fin 3 → Bool
abbrev Edge := Fin 3 × Bool × Bool

def endCorner (e : Edge) (s : Bool) : Corner := fun j =>
  if j = e.1 then s else if j = e.1+1 then e.2.1 else e.2.2

noncomputable section

def cornerPoint (r : ℝ) (v : Corner) : Point := fun j => if v j then r else -r

def edgePoint (r : ℝ) (e : Edge) (t : ℝ) : Point := fun j =>
  if j = e.1 then t else cornerPoint r (endCorner e false) j

def box (r : ℝ) : Set Point := {x | ∀ j, |x j| ≤ r}
def openBox (r : ℝ) : Set Point := {x | ∀ j, |x j| < r}

def solid (p : Fin 6 → Halfspace) : Set Point :=
  {x | ∀ i, x ∈ (p i).closedSide}

theorem solid_convex (p : Fin 6 → Halfspace) : Convex ℝ (solid p) := by
  have h : solid p = ⋂ i, (p i).closedSide := by ext x; simp [solid]
  rw [h]
  exact convex_iInter fun i => (p i).convex_closedSide

theorem outside_iff {p : Fin 6 → Halfspace} {x : Point} :
    x ∉ solid p ↔ ∃ i, (p i).offset < (p i).normal x := by
  change (¬ ∀ i, (p i).normal x ≤ (p i).offset) ↔ _
  simp only [not_forall, not_le]

theorem convex_box (r : ℝ) : Convex ℝ (box r) := by
  have h : box r = Set.Icc (fun _ => -r) (fun _ => r) := by
    ext x
    exact ⟨fun hx => ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩,
      fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩⟩
  rw [h]
  exact convex_Icc _ _

theorem edge_in_box {r t : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ r) (e : Edge) :
    edgePoint r e t ∈ box r := by
  intro i
  by_cases hi : i = e.1
  · simpa [edgePoint, hi] using ht
  · simp [edgePoint, hi, cornerPoint, apply_ite abs, abs_of_nonneg hr]

theorem edge_continuous (r : ℝ) (e : Edge) : Continuous (edgePoint r e) := by
  apply continuous_pi
  intro j
  by_cases hj : j = e.1 <;> simp [edgePoint, hj] <;> fun_prop

@[simp] theorem end_false (r : ℝ) (e : Edge) :
    edgePoint r e (-r) = cornerPoint r (endCorner e false) := by
  ext j
  by_cases h : j = e.1 <;> simp [edgePoint, endCorner, cornerPoint, h]

@[simp] theorem end_true (r : ℝ) (e : Edge) :
    edgePoint r e r = cornerPoint r (endCorner e true) := by
  ext j
  by_cases h : j = e.1 <;> simp [edgePoint, endCorner, cornerPoint, h]

theorem edge_affine (r : ℝ) (e : Edge) (t u a b : ℝ) (hab : a+b=1) :
    edgePoint r e (a*t+b*u) = a • edgePoint r e t + b • edgePoint r e u := by
  funext j
  by_cases hj : j = e.1
  · simp [edgePoint, hj, smul_eq_mul]
  · simp [edgePoint, hj, smul_eq_mul, ← add_mul, hab]

/-- An edge of a convex solid cuts out an interval in its parameter. -/
theorem edge_interval (r : ℝ) (e : Edge) (p : Fin 6 → Halfspace) :
    Set.OrdConnected ((edgePoint r e) ⁻¹' solid p) := by
  apply Convex.ordConnected
  intro x hx y hy a b ha hb hab
  change edgePoint r e (a*x+b*y) ∈ solid p
  rw [edge_affine _ _ _ _ _ _ hab]
  exact solid_convex p hx hy ha hb hab

/-- Encode the edge parallel to `i` through a point whose other coordinates
are box endpoints. This includes corners, which are incident with three edges. -/
theorem exists_edge_of_saturated {r : ℝ} (x : Point) (i : Fin 3)
    (h : ∀ j, j ≠ i → |x j| = r) :
    ∃ e : Edge, edgePoint r e (x i) = x := by
  let s : Fin 3 → Bool := fun j => decide (x j = r)
  refine ⟨(i,s (i+1),s (i+2)), ?_⟩
  funext j
  have val (k : Fin 3) (hk : k ≠ i) : (if s k then r else -r) = x k := by
    rcases le_total 0 (x k) with hp | hn
    · have he : x k = r := by simpa [abs_of_nonneg hp] using h k hk
      simp [s, he]
    · have he : -x k = r := by simpa [abs_of_nonpos hn] using h k hk
      by_cases hh : x k = r
      · simp [s, hh]
      · simp [s, hh]
        linarith
  fin_cases i <;> fin_cases j <;> first | rfl | (apply val; decide)

end
end CubeRegions.Elementary
