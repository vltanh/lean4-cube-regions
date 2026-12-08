module

public import CubeRegions.Three.Escher.EscherCube
public import CubeRegions.Three.Escher.WitnessMasks
public import CubeRegions.Three.Escher.Exterior

/-! Exact region count for the specified Escher configuration. Strict supporting
halfspaces give convex chambers. For a point inside at least one cube, the
three coordinate signs and the six unsigned inequalities determine its chamber.
The mask decoder identifies a rational witness in it. -/

@[expose] public section

namespace CubeRegions.Escher

open Set

noncomputable section

private def pack (f : Fin 3 → Bool) : Mask := (f 0, f 1, f 2)

@[simp] private theorem read_pack (f : Fin 3 → Bool) (i : Fin 3) :
    readMask (pack f) i = f i := by
  fin_cases i <;> rfl

private def axisMask (x : Point) := pack fun i => decide (1 < |x i|)

private def diagonalMask (x : Point) :=
  pack fun i => decide (Real.sqrt 2 < |x (i+1)| + |x (i+2)|)

private def signBit (u : ℝ) : Bool := decide (u < 0)
private def signMask (x : Point) := pack fun i => signBit (x i)

private theorem admissible {x : Point} {k : Fin 3} (hk : x ∈ openBody k) :
    legalMasks (axisMask x) (diagonalMask x) := by
  obtain ⟨h₁,h₂⟩ := hk
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  simp only [legalMasks, axisMask, diagonalMask, read_pack, decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  refine ⟨⟨k,h₁.le,h₂.le⟩, ?_, ?_⟩
  · intro i j hi hj
    by_contra hne
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num at h₁ h₂ hi hj hne <;> linarith
  · intro i hi
    fin_cases k <;> fin_cases i <;> norm_num at * <;> linarith

private theorem signed_correct (u : ℝ) : signed (signBit u) u = |u| := by
  rcases lt_or_ge u 0 with h | h
  · simp [signBit, signed, h, abs_of_neg h]
  · simp [signBit, signed, not_lt.mpr h, abs_of_nonneg h]

private theorem wrong_sign {s : Bool} {u : ℝ} (h : s ≠ signBit u) : signed s u ≤ 0 := by
  rcases lt_or_ge u 0 with hu | hu
  · cases s <;> simp_all [signed, signBit, hu.le]
  · cases s <;> simp_all [signed, signBit, not_lt.mpr hu]

private theorem signed_le_abs (s : Bool) (u : ℝ) : signed s u ≤ |u| := by
  by_cases h : s = signBit u
  · rw [h, signed_correct]
  · exact (wrong_sign h).trans (abs_nonneg u)

private theorem axis_above (s : Bool) (u : ℝ) :
    1 < signed s u ↔ 1 < |u| ∧ s = signBit u := by
  constructor
  · intro h
    refine ⟨h.trans_le (signed_le_abs s u), ?_⟩
    by_contra hn
    linarith [wrong_sign hn]
  · rintro ⟨h, rfl⟩
    rwa [signed_correct]

private theorem diagonal_above (s t : Bool) {u v : ℝ}
    (hu : |u| < Real.sqrt 2) (hv : |v| < Real.sqrt 2) :
    Real.sqrt 2 < signed s u + signed t v ↔
      Real.sqrt 2 < |u| + |v| ∧ s = signBit u ∧ t = signBit v := by
  constructor
  · intro h
    refine ⟨h.trans_le (add_le_add (signed_le_abs _ _) (signed_le_abs _ _)), ?_, ?_⟩
    · by_contra hn
      linarith [wrong_sign hn, signed_le_abs t v]
    · by_contra hn
      linarith [wrong_sign hn, signed_le_abs s u]
  · rintro ⟨h,rfl,rfl⟩
    simpa only [signed_correct] using h

private theorem masks_read_faces {x : Point} {k : Fin 3} (hk : x ∈ openBody k)
    (i : Fin 3) (f : Face) :
    aboveMask (axisMask x) (diagonalMask x) (signMask x) i f = true ↔
      level f < faceValue x i f := by
  rcases f with s | ⟨s,t⟩
  · simpa [axisMask, signMask, aboveMask, level, faceValue] using (axis_above s (x i)).symm
  · simpa [diagonalMask, signMask, aboveMask, level, faceValue, and_assoc] using
      (diagonal_above s t (openBody_coord_lt hk (i+1)) (openBody_coord_lt hk (i+2))).symm

private theorem boundary_has_plane {x : Point} {i : Fin 3} (hx : x ∈ frontier (body i)) :
    ∃ f : Face, faceValue x i f = level f := by
  rw [frontier_body] at hx
  obtain ⟨⟨ha,hd⟩,ho⟩ := hx
  by_cases h : |x i| < 1
  · refine ⟨.inr (signBit (x (i+1)), signBit (x (i+2))), ?_⟩
    change signed _ _ + signed _ _ = _
    rw [signed_correct, signed_correct]
    exact le_antisymm hd (le_of_not_gt fun h' => ho ⟨h,h'⟩)
  · exact ⟨.inl (signBit (x i)), (signed_correct (x i)).trans (le_antisymm ha (le_of_not_gt h))⟩

private theorem face_linear (i : Fin 3) (f : Face) :
    IsLinearMap ℝ (fun x : Point => faceValue x i f) := by
  rcases f with s | ⟨s,t⟩
  · cases s <;> constructor <;> intros <;> simp [faceValue, signed, smul_eq_mul]
    ring
  · cases s <;> cases t <;> constructor <;> intros <;> simp [faceValue, signed, smul_eq_mul] <;> ring

private def sideOf (w : Witness) (i : Fin 3) (f : Face) : Set Point :=
  if code w i f = true then {x | level f < faceValue x i f}
  else {x | faceValue x i f < level f}

private def chamber (w : Witness) : Set Point := ⋂ i, ⋂ f, sideOf w i f

private theorem chamber_convex (w : Witness) : Convex ℝ (chamber w) := by
  apply convex_iInter
  intro i
  apply convex_iInter
  intro f
  unfold sideOf
  split
  · exact convex_halfSpace_gt (face_linear i f) (level f)
  · exact convex_halfSpace_lt (face_linear i f) (level f)

private theorem chamber_free (w : Witness) : chamber w ⊆ wallsᶜ := by
  intro x hx
  have avoid (i : Fin 3) : x ∉ frontier (body i) := by
    intro h
    obtain ⟨f,he⟩ := boundary_has_plane h
    have hh := mem_iInter.mp (mem_iInter.mp hx i) f
    unfold sideOf at hh
    split at hh
    · exact (ne_of_gt hh) he
    · exact (ne_of_lt hh) he
  change x ∉ (frontier (body 0) ∪ frontier (body 1) ∪ frontier (body 2))
  exact fun h => h.elim (fun h' => h'.elim (avoid 0) (avoid 1)) (avoid 2)

private theorem in_chamber {w : Witness} {x : Point} {k : Fin 3}
    (hk : x ∈ openBody k) (hx : x ∈ wallsᶜ)
    (hs : ∀ i f, code w i f = true ↔ level f < faceValue x i f) :
    x ∈ chamber w := by
  refine mem_iInter.mpr fun i => mem_iInter.mpr fun f => ?_
  unfold sideOf
  split
  · exact (hs i f).mp ‹_›
  · have hn : ¬ level f < faceValue x i f := fun h => ‹code w i f ≠ true› ((hs i f).mpr h)
    have hne : faceValue x i f ≠ level f :=
      fun h => hx (wall_subset i (supporting_plane_hits hk f h))
    exact lt_of_le_of_ne (le_of_not_gt hn) hne

/-- Every bounded component of the Escher complement contains its decoded witness. -/
theorem region_surjective : Function.Surjective region := by
  intro D
  obtain ⟨x,hx,k,hk⟩ := region_meets_open D
  obtain ⟨base,hbase,hD⟩ := D.property.1
  have hxb : x ∈ connectedComponentIn wallsᶜ base := hD ▸ hx
  have hfree := connectedComponentIn_subset _ _ hxb
  obtain ⟨w,hw⟩ := witness_for_masks _ _ (signMask x) (admissible hk)
  have hxc : x ∈ chamber w := in_chamber hk hfree (fun i f => by
    rw [hw i f]
    exact masks_read_faces hk i f)
  obtain ⟨j,hj⟩ := point_in_open w
  have hpc : point w ∈ chamber w := in_chamber hj (point_free w) (code_true w)
  have hcomp : x ∈ connectedComponentIn wallsᶜ (point w) :=
    (chamber_convex w).isPreconnected.subset_connectedComponentIn hpc (chamber_free w) hxc
  exact ⟨w, Subtype.ext ((connectedComponentIn_eq hcomp).trans
    ((connectedComponentIn_eq hxb).symm.trans hD.symm))⟩

/-- The explicit configuration has exactly 67 bounded regions. -/
theorem attains :
    Cardinal.mk (BoundedRegion (surfaces (cube 0).carrier (cube 1).carrier (cube 2).carrier)) = 67 := by
  simp only [cube_carrier]
  refine le_antisymm ?_ lower_bound
  calc
    Cardinal.mk (BoundedRegion walls) ≤ Cardinal.mk Witness :=
      Cardinal.mk_le_of_surjective region_surjective
    _ = 67 := by simp [Cardinal.mk_fintype, witness_count]

/-- Exact count for the three closed solids specified directly by inequalities. -/
theorem body_region_count : Cardinal.mk (BoundedRegion (surfaces (body 0) (body 1) (body 2))) = 67 := by
  simpa only [cube_carrier] using attains

end
end CubeRegions.Escher
