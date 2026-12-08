module

public import CubeRegions.Three.Escher.Sharpness

/-! A point outside all three concentric solids can move radially to infinity
without meeting any of their surfaces. -/

@[expose] public section

namespace CubeRegions.Escher

noncomputable section

open Set

private theorem body_of_scaled_mem {x : Point} {i : Fin 3} {t : ℝ} (ht : 1 ≤ t)
    (hx : t • x ∈ body i) : x ∈ body i := by
  have hnonneg : 0 ≤ t := zero_le_one.trans ht
  change |t * x i| ≤ 1 ∧ |t * x (i+1)| + |t * x (i+2)| ≤ Real.sqrt 2 at hx
  simp only [abs_mul, abs_of_nonneg hnonneg] at hx
  have h (j : Fin 3) : |x j| ≤ t * |x j| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg (x j))
  exact ⟨(h i).trans hx.1, (add_le_add (h (i+1)) (h (i+2))).trans hx.2⟩

private theorem exterior_component_unbounded {x : Point} (outside : ∀ i, x ∉ body i) :
    ¬ Bornology.IsBounded (connectedComponentIn wallsᶜ x) := by
  let ray : Set Point := (fun t : ℝ => t • x) '' Ici 1
  have hmem : x ∈ ray := ⟨1, le_rfl, one_smul ℝ x⟩
  have hconn : IsPreconnected ray :=
    isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
  have hfree : ray ⊆ wallsᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have h (i : Fin 3) : t • x ∉ frontier (body i) := fun hf =>
      outside i (body_of_scaled_mem ht ((body_closed i).frontier_subset hf))
    simp [walls, surfaces, h]
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hb.subset (hconn.subset_connectedComponentIn hmem hfree))
  have hxne : x ≠ 0 := by
    rintro rfl
    exact outside 0 (by simp [body, Real.sqrt_nonneg])
  have hp := norm_pos_iff.mpr hxne
  let t := max 1 ((C+1) / ‖x‖)
  have ht : 1 ≤ t := le_max_left _ _
  have hh : C+1 ≤ t * ‖x‖ := (div_le_iff₀ hp).mp (le_max_right _ _)
  have hsmall := hC (t • x) ⟨t, ht, rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hsmall
  linarith

theorem region_meets_open (D : BoundedRegion walls) :
    ∃ x ∈ D.val, ∃ i, x ∈ openBody i := by
  classical
  obtain ⟨⟨x, hx, he⟩, hb⟩ := D.property
  refine ⟨x, he.symm ▸ mem_connectedComponentIn hx, ?_⟩
  by_contra! ho
  have outside (i : Fin 3) : x ∉ body i := by
    intro hi
    apply hx
    apply wall_subset i
    rw [frontier_body]
    exact ⟨hi, ho i⟩
  exact exterior_component_unbounded outside (he ▸ hb)

end
end CubeRegions.Escher
