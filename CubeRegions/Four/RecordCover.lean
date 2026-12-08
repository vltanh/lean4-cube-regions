module

public import CubeRegions.Four.Upper
public import CubeRegions.Four.RecordCubes
public import CubeRegions.Four.CertificateSound

/-! The strict half-space patches are an open cover of the nonexterior part
of the complement of the four concrete cubes. -/

@[expose] public section

namespace CubeRegions.Four.Record

noncomputable section
open Set Certificate

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def walls : Set Point := Four.surfaces (cube 0).carrier (cube 1).carrier
  (cube 2).carrier (cube 3).carrier

def outside : Set Point := {x | ∀ i : Fin 4, x ∉ (cube i).carrier}

abbrev patch (m : Fin 15) (p : Fin (patchCount (m.val + 1))) : Set Point :=
  cell (patchRows (m.val + 1) p.val)

private def level (i : Fin 4) : ℝ := (denominator i : ℝ)

private theorem level_pos (i : Fin 4) : 0 < level i := by
  fin_cases i <;> norm_num [level, denominator]

private def side (i : Fin 4) (f : Fin 6) (x : Point) : ℝ :=
  ![numerator i 0 x, -numerator i 0 x, numerator i 1 x, -numerator i 1 x,
    numerator i 2 x, -numerator i 2 x] f

private theorem side_smul (i : Fin 4) (f : Fin 6) (x : Point) (t : ℝ) :
    side i f (t • x) = t * side i f x := by
  fin_cases f <;> simp [side, numerator, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem row_slacks (i : Fin 4) (f : Fin 6) (x : Point) :
    (oriented (12*i.val + 2*f.val)).slack x = level i - side i f x ∧
    (oriented (12*i.val + 2*f.val + 1)).slack x = side i f x - level i := by
  fin_cases i <;> fin_cases f <;> constructor <;>
    norm_num [oriented, faces, Row.reverse, Row.slack, side, level, numerator, axes,
      denominator] <;> ring

private theorem mem_solid {i : Fin 4} {x : Point} :
    x ∈ (cube i).carrier ↔ ∀ f, side i f x ≤ level i := by
  rw [cube_carrier]
  constructor
  · intro h f
    have h0 := abs_le.mp (h 0)
    have h1 := abs_le.mp (h 1)
    have h2 := abs_le.mp (h 2)
    fin_cases f <;> simp [side, level] <;> linarith
  · intro h j
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    simp [side, level] at h0 h1 h2 h3 h4 h5
    apply abs_le.mpr
    fin_cases j
    · change -(denominator i : ℝ) ≤ numerator i 0 x ∧ numerator i 0 x ≤ (denominator i : ℝ)
      exact ⟨by linarith only [h1], h0⟩
    · change -(denominator i : ℝ) ≤ numerator i 1 x ∧ numerator i 1 x ≤ (denominator i : ℝ)
      exact ⟨by linarith only [h3], h2⟩
    · change -(denominator i : ℝ) ≤ numerator i 2 x ∧ numerator i 2 x ≤ (denominator i : ℝ)
      exact ⟨by linarith only [h5], h4⟩

private theorem strict_interior {i : Fin 4} {x : Point} :
    x ∈ interior (cube i).carrier ↔ ∀ f, side i f x < level i := by
  constructor
  · intro hx
    have ho : IsOpen ((fun t : ℝ => t • x) ⁻¹' interior (cube i).carrier) :=
      isOpen_interior.preimage (continuous_id.smul continuous_const)
    have hone : (1 : ℝ) ∈ (fun t : ℝ => t • x) ⁻¹' interior (cube i).carrier := by
      simpa using hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 1 hone
    let t := 1 + r/2
    have ht : 1 < t := by dsimp [t]; linarith
    have hnear : t ∈ Metric.ball (1 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
      dsimp [t]
      linarith
    have hs := mem_solid.mp (interior_subset (hball hnear) : t • x ∈ (cube i).carrier)
    intro f
    have hf := hs f
    rw [side_smul] at hf
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ht) ((level_pos i).trans_le h)]
  · intro hx
    let U : Set Point := ⋂ f : Fin 6, {y | side i f y < level i}
    have ho : IsOpen U := isOpen_iInter_of_finite fun f => by
      apply isOpen_lt _ continuous_const
      have hc (j : Fin 3) : Continuous (fun y : Point => numerator i j y) := by
        unfold numerator
        fun_prop
      fin_cases f
      · exact hc 0
      · exact (hc 0).neg
      · exact hc 1
      · exact (hc 1).neg
      · exact hc 2
      · exact (hc 2).neg
    have hs : U ⊆ (cube i).carrier := fun y hy =>
      mem_solid.mpr fun f => (show side i f y < level i from mem_iInter.mp hy f).le
    exact interior_maximal hs ho (mem_iInter.mpr hx)

private theorem free_iff {x : Point} :
    x ∈ wallsᶜ ↔ ∀ i : Fin 4, x ∉ frontier (cube i).carrier := by
  change (¬ (((x ∈ frontier (cube 0).carrier ∨ x ∈ frontier (cube 1).carrier) ∨
    x ∈ frontier (cube 2).carrier) ∨ x ∈ frontier (cube 3).carrier)) ↔ _
  constructor
  · intro h i
    fin_cases i <;> intro hf <;> apply h <;> tauto
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    tauto

private def digit (m p : Nat) (i : Fin 4) : Fin 6 :=
  ⟨faceDigit m p i.val, Nat.mod_lt _ (by decide : 0 < 6)⟩

/-- Interpret the rows belonging to an inside cube and the selected row of
each outside cube. Base-six digit order is fixed by the certificate. -/
private theorem patch_iff (m : Fin 15) (p : Fin (patchCount (m.val + 1))) (x : Point) :
    x ∈ patch m p ↔ ∀ i : Fin 4,
      if insideBit (m.val + 1) i.val then ∀ f, side i f x < level i
      else level i < side i (digit (m.val + 1) p.val i) x := by
  constructor
  · intro hx i
    have hrows := fun (r : Nat) (hr : r ∈ patchRows (m.val + 1) p.val) => hx r hr
    cases hbit : insideBit (m.val + 1) i.val with
    | false =>
      simp [hbit]
      let f := digit (m.val + 1) p.val i
      have hr : 12*i.val + 2*f.val + 1 ∈ patchRows (m.val + 1) p.val := by
        apply List.mem_flatMap.mpr
        refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
        simp [hbit, f, digit]
      have hv := hrows _ hr
      rw [(row_slacks i f x).2] at hv
      exact sub_pos.mp hv
    | true =>
      simp [hbit]
      intro f
      have hr : 12*i.val + 2*f.val ∈ patchRows (m.val + 1) p.val := by
        apply List.mem_flatMap.mpr
        refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
        simp only [hbit, ite_true, List.mem_map]
        exact ⟨f.val, List.mem_range.mpr f.isLt, rfl⟩
      have hv := hrows _ hr
      rw [(row_slacks i f x).1] at hv
      exact sub_pos.mp hv
  · intro h r hr
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
    let i : Fin 4 := ⟨a, List.mem_range.mp ha⟩
    have hi := h i
    cases hb : insideBit (m.val + 1) a with
    | false =>
      simp [hb] at hr
      subst r
      have hv : level i < side i (digit (m.val + 1) p.val i) x := by simpa [i, hb] using hi
      exact ((row_slacks i (digit (m.val + 1) p.val i) x).2).symm ▸ sub_pos.mpr hv
    | true =>
      simp only [hb, ite_true, List.mem_map] at hr
      rcases hr with ⟨b, hb', rfl⟩
      let f : Fin 6 := ⟨b, List.mem_range.mp hb'⟩
      have hs : ∀ f, side i f x < level i := by simpa [i, hb] using hi
      exact ((row_slacks i f x).1).symm ▸ sub_pos.mpr (hs f)

private theorem has_inside : ∀ m : Fin 15, ∃ i : Fin 4, insideBit (m.val + 1) i.val = true := by
  decide +kernel

private theorem masks_differ : ∀ m n : Fin 15, m ≠ n →
    ∃ i : Fin 4, insideBit (m.val + 1) i.val ≠ insideBit (n.val + 1) i.val := by
  decide +kernel

private theorem patch_status {m : Fin 15} {p : Fin (patchCount (m.val + 1))} {x : Point}
    (hx : x ∈ patch m p) (i : Fin 4) :
    (insideBit (m.val + 1) i.val = true ↔ x ∈ (cube i).carrier) ∧
    x ∉ frontier (cube i).carrier := by
  have h := (patch_iff m p x).mp hx i
  rw [(cube i).compact_carrier.isClosed.frontier_eq]
  cases hb : insideBit (m.val + 1) i.val with
  | false =>
    simp [hb] at h
    have hn : x ∉ (cube i).carrier := fun hc => (not_lt_of_ge (mem_solid.mp hc _)) h
    simp [hn]
  | true =>
    simp [hb] at h
    have hi := strict_interior.mpr h
    have hc := interior_subset hi
    simp [hi, hc]

theorem outside_open : IsOpen outside := by
  have he : outside = ⋂ i : Fin 4, (cube i).carrierᶜ := by ext; simp [outside]
  rw [he]
  exact isOpen_iInter_of_finite fun i => (cube i).compact_carrier.isClosed.isOpen_compl

theorem outside_disjoint_patch (m : Fin 15) (p : Fin (patchCount (m.val + 1))) :
    Disjoint outside (patch m p) := by
  apply Set.disjoint_left.mpr
  intro x ho hp
  obtain ⟨i, hi⟩ := has_inside m
  exact ho i ((patch_status hp i).1.mp hi)

theorem patch_disjoint_of_mask_ne {m n : Fin 15} (hmn : m ≠ n)
    (p : Fin (patchCount (m.val + 1))) (q : Fin (patchCount (n.val + 1))) :
    Disjoint (patch m p) (patch n q) := by
  apply Set.disjoint_left.mpr
  intro x hp hq
  obtain ⟨i, hi⟩ := masks_differ m n hmn
  have he := (patch_status hp i).1.trans (patch_status hq i).1.symm
  cases ha : insideBit (m.val + 1) i.val <;> cases hb : insideBit (n.val + 1) i.val <;>
    simp_all

private def maskCode (a : Fin 4 → Fin 7) : Nat :=
  (if a 0 = 0 then 1 else 0) + (if a 1 = 0 then 2 else 0) +
  (if a 2 = 0 then 4 else 0) + (if a 3 = 0 then 8 else 0)

private def patchCode (a : Fin 4 → Fin 7) : Nat :=
  ([a 0, a 1, a 2, a 3] : List (Fin 7)).foldr
    (fun f n => if f = 0 then n else (f.val-1) + 6*n) 0

private def CodeOK (a : Fin 4 → Fin 7) : Prop :=
  ((∃ i, a i = 0) → 0 < maskCode a) ∧ maskCode a < 16 ∧
  patchCode a < patchCount (maskCode a) ∧
  ∀ i, (if insideBit (maskCode a) i.val then (a i).val = 0
        else (a i).val = faceDigit (maskCode a) (patchCode a) i.val + 1)

private instance (a : Fin 4 → Fin 7) : Decidable (CodeOK a) := by unfold CodeOK; infer_instance

private theorem code_ok (a : Fin 4 → Fin 7) : CodeOK a := by
  have hall : ∀ w x y z : Fin 7, CodeOK ![w,x,y,z] := by decide +kernel
  have e : ![a 0, a 1, a 2, a 3] = a := by funext i; fin_cases i <;> rfl
  rw [← e]
  exact hall _ _ _ _

private def fits (i : Fin 4) (a : Fin 7) (x : Point) : Prop :=
  (a.val = 0 → ∀ f, side i f x < level i) ∧
  ∀ f : Fin 6, a.val = f.val + 1 → level i < side i f x

private theorem choose_side {x : Point} (hx : x ∈ wallsᶜ) (i : Fin 4) :
    ∃ a : Fin 7, fits i a x := by
  by_cases h : x ∈ (cube i).carrier
  · have hf := free_iff.mp hx i
    rw [(cube i).compact_carrier.isClosed.frontier_eq] at hf
    have hi : x ∈ interior (cube i).carrier := by
      by_contra hn
      exact hf ⟨h, hn⟩
    refine ⟨0, fun _ => strict_interior.mp hi, ?_⟩
    intro f hbad
    change 0 = f.val + 1 at hbad
    omega
  · rw [mem_solid] at h
    push Not at h
    obtain ⟨f, hf⟩ := h
    let a : Fin 7 := ⟨f.val + 1, by omega⟩
    refine ⟨a, ?_, ?_⟩
    · intro impossible
      change f.val + 1 = 0 at impossible
      omega
    · intro j hj
      change f.val + 1 = j.val + 1 at hj
      have e : j = f := Fin.ext (by omega)
      simpa [e] using hf

theorem cover_point {x : Point} :
    x ∈ wallsᶜ ↔ x ∈ outside ∨ ∃ m p, x ∈ patch m p := by
  classical
  constructor
  · intro hx
    by_cases ho : x ∈ outside
    · exact Or.inl ho
    right
    choose a ha using choose_side hx
    have hz : ∃ i, a i = 0 := by
      by_contra! hn
      apply ho
      intro i hi
      have hna : (a i).val ≠ 0 := fun h => hn i (Fin.ext h)
      let f : Fin 6 := ⟨(a i).val - 1, by have := (a i).isLt; omega⟩
      have hv := (ha i).2 f (by dsimp [f]; omega)
      exact (not_lt_of_ge (mem_solid.mp hi f)) hv
    obtain ⟨hm, hl, hp, henc⟩ := code_ok a
    have hpos := hm hz
    let m : Fin 15 := ⟨maskCode a - 1, by omega⟩
    have he : m.val + 1 = maskCode a := by dsimp [m]; omega
    let p : Fin (patchCount (m.val + 1)) := ⟨patchCode a, by rwa [he]⟩
    refine ⟨m, p, (patch_iff _ _ _).mpr ?_⟩
    intro i
    have hi := henc i
    change (if insideBit (m.val + 1) i.val then ∀ f, side i f x < level i
      else level i < side i (digit (m.val + 1) (patchCode a) i) x)
    rw [he]
    cases hb : insideBit (maskCode a) i.val with
    | false =>
      simp [hb] at hi ⊢
      exact (ha i).2 _ hi
    | true =>
      simp [hb] at hi ⊢
      exact (ha i).1 (congrArg Fin.val hi)
  · rintro (ho | ⟨m,p,hp⟩)
    · exact free_iff.mpr fun i hf => ho i ((cube i).compact_carrier.isClosed.frontier_subset hf)
    · exact free_iff.mpr fun i => (patch_status hp i).2

theorem patch_union_bounded : Bornology.IsBounded (⋃ m, ⋃ p, patch m p) := by
  let K := (cube 0).carrier ∪ (cube 1).carrier ∪ (cube 2).carrier ∪ (cube 3).carrier
  have hk : IsCompact K := (((cube 0).compact_carrier.union (cube 1).compact_carrier).union
    (cube 2).compact_carrier).union (cube 3).compact_carrier
  apply hk.isBounded.subset
  intro x hx
  obtain ⟨m, y⟩ := mem_iUnion.mp hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp y
  obtain ⟨i, hi⟩ := has_inside m
  have hs := (patch_status hp i).1.mp hi
  change ((_ ∨ _) ∨ _) ∨ _
  fin_cases i <;> tauto

theorem outside_component_unbounded {x : Point} (hx : x ∈ outside) :
    ¬ Bornology.IsBounded (connectedComponentIn wallsᶜ x) := by
  let ray : Set Point := (fun t : ℝ => t • x) '' Ici 1
  have hmem : x ∈ ray := ⟨1, le_rfl, one_smul ℝ x⟩
  have hconn : IsPreconnected ray :=
    isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
  have hfree : ray ⊆ wallsᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    apply cover_point.mpr
    left
    intro i hi
    apply hx i
    apply mem_solid.mpr
    intro f
    have hs := mem_solid.mp hi f
    rw [side_smul] at hs
    by_contra! h
    have hp := (level_pos i).trans h
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hp.le]
  intro hb
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
    (hb.subset (hconn.subset_connectedComponentIn hmem hfree))
  have hxne : x ≠ 0 := by
    rintro rfl
    apply hx 0
    rw [cube_carrier]
    intro j
    simp [numerator, denominator]
  have hpos := norm_pos_iff.mpr hxne
  let t := max 1 ((C+1)/‖x‖)
  have ht : 1 ≤ t := le_max_left _ _
  have hh : C+1 ≤ t*‖x‖ := (div_le_iff₀ hpos).mp (le_max_right _ _)
  have hsmall := hC (t • x) ⟨t, ht, rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hsmall
  linarith

end
end CubeRegions.Four.Record
