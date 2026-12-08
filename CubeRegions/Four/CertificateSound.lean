module

public import CubeRegions.Defs
public import CubeRegions.Four.Certificate

/-! Real semantics of the two local certificate checks. A successful sample
constructs an actual real point in the open cell. A supported positive
dependence rules out every real point in the cell. -/

@[expose] public section

namespace CubeRegions.Four.Certificate

noncomputable section

def Row.slack (r : Row) (p : Point) : ℝ :=
  (r.offset : ℝ) - ((r.x : ℝ)*p 0 + (r.y : ℝ)*p 1 + (r.z : ℝ)*p 2)

def cell (ids : List Nat) : Set Point :=
  {p | ∀ i ∈ ids, 0 < (oriented i).slack p}

theorem cell_append (a b : List Nat) : cell (a ++ b) = cell a ∩ cell b := by
  ext p
  simp [cell, List.mem_append, or_imp, forall_and]

theorem cell_open (ids : List Nat) : IsOpen (cell ids) := by
  induction ids with
  | nil => simpa [cell] using (isOpen_univ : IsOpen (Set.univ : Set Point))
  | cons i ids ih =>
    have h : cell (i :: ids) = {p : Point | 0 < (oriented i).slack p} ∩ cell ids := by
      ext p
      simp [cell]
    rw [h]
    apply IsOpen.inter _ ih
    apply isOpen_lt continuous_const
    unfold Row.slack
    fun_prop

private theorem slack_combo (r : Row) (x y : Point) {a b : ℝ} (hab : a + b = 1) :
    r.slack (a • x + b • y) = a*r.slack x + b*r.slack y := by
  simp only [Row.slack, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(r.offset : ℝ) * hab

theorem cell_convex (ids : List Nat) : Convex ℝ (cell ids) := by
  intro x hx y hy a b ha hb hab i hi
  rw [slack_combo _ _ _ hab]
  rcases lt_or_eq_of_le ha with ha' | ha'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i hi)) (mul_nonneg hb (hy i hi).le)
  · have hb' : b = 1 := by linarith
    simpa [← ha', hb'] using hy i hi

def Sample.toPoint (s : Sample) : Point :=
  ![(s.x : ℝ) / s.den, (s.y : ℝ) / s.den, (s.z : ℝ) / s.den]

theorem sampled_mem {ids : List Nat} {s : Sample} (h : sampled ids s = true) :
    s.toPoint ∈ cell ids := by
  simp only [sampled, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hd : 0 < (s.den : ℝ) := by exact_mod_cast h.1
  intro i hi
  let r := oriented i
  have hr : r.x*s.x + r.y*s.y + r.z*s.z < r.offset*s.den := h.2 i hi
  apply sub_pos.mpr
  change (r.x : ℝ)*((s.x : ℝ)/s.den) + (r.y : ℝ)*((s.y : ℝ)/s.den) +
    (r.z : ℝ)*((s.z : ℝ)/s.den) < (r.offset : ℝ)
  simp only [← mul_div_assoc, ← add_div, div_lt_iff₀ hd]
  exact_mod_cast hr

private theorem slack_addMultiple (s r : Row) (w : Int) (p : Point) :
    (s.addMultiple r w).slack p = s.slack p + (w : ℝ)*r.slack p := by
  simp only [Row.addMultiple, Row.slack, Int.cast_add, Int.cast_mul]
  ring

private def accumulate (a : Row) (t : Nat × Nat) : Row :=
  a.addMultiple (oriented t.1) (Int.ofNat t.2)

private def weightedSlack (p : Point) (t : Nat × Nat) : ℝ :=
  (t.2 : ℝ)*(oriented t.1).slack p

private theorem slack_fold (c : Circuit) (a : Row) (p : Point) :
    (c.foldl accumulate a).slack p = a.slack p + (c.map (weightedSlack p)).sum := by
  induction c generalizing a with
  | nil => simp
  | cons t c ih =>
    simp only [List.foldl_cons, ih, accumulate, slack_addMultiple, List.map_cons,
      List.sum_cons, weightedSlack, Int.ofNat_eq_natCast, Int.cast_natCast] <;> ring

/-- Every Farkas circuit in the table passes its individual arithmetic check. -/
theorem circuit_valid (i : Nat) (hi : i < circuitCount) : circuitOK i = true := by
  have hi' : i < 505 := hi
  have hb : i / 32 < 16 := by omega
  have hbatches : (List.range 16).all checkCircuitBatch = true := circuitAudit_passes
  have hv := List.all_eq_true.mp hbatches (i/32) (List.mem_range.mpr hb)
  have hr : i % 32 < min 32 (circuitCount - 32*(i/32)) := by
    unfold circuitCount
    omega
  unfold checkCircuitBatch at hv
  have he := List.all_eq_true.mp hv (i%32) (List.mem_range.mpr hr)
  have hindex : 32*(i/32) + i%32 = i := by omega
  simpa only [hindex] using he

/-- A positive circuit supported on the given inequalities contradicts the
existence of a real point satisfying all of them strictly. -/
theorem blocked_empty {ids : List Nat} {i : Nat} (hb : blocked ids i = true) :
    cell ids = ∅ := by
  simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  have hc := circuit_valid i hb.1
  let c := circuitAt i
  let zeroRow : Row := ⟨0, 0, 0, 0⟩
  let total := c.foldl accumulate zeroRow
  have hne : c ≠ [] := by
    intro he
    change circuitAt i = [] at he
    simp [circuitOK, he] at hc
  simp only [circuitOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc] at hc
  have hw : ∀ t ∈ c, t.1 < 48 ∧ 0 < t.2 := hc.2.1
  have hzero : total.x = 0 ∧ total.y = 0 ∧ total.z = 0 ∧ total.offset ≤ 0 := hc.2.2
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hpos : 0 < (c.map (weightedSlack p)).sum := by
    apply List.sum_pos
    · intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      have hrow : t.1 ∈ ids := by simpa using hb.2 t ht
      exact mul_pos (by exact_mod_cast (hw t ht).2) (hp t.1 hrow)
    · simpa using hne
  have ht : total.slack p = (c.map (weightedSlack p)).sum := by
    simpa [zeroRow, Row.slack] using slack_fold c zeroRow p
  have ho : (total.offset : ℝ) ≤ 0 := by exact_mod_cast hzero.2.2.2
  have hnonpos : total.slack p ≤ 0 := by
    simpa [Row.slack, hzero.1, hzero.2.1, hzero.2.2.1] using ho
  rw [← ht] at hpos
  exact (not_lt_of_ge hnonpos) hpos

/-- Retrieve the audited entry for actual membership mask `j.val + 1`. -/
theorem maskEntry_valid (j : Fin 15) {d : MaskData} (hd : maskTable[j.val]? = some d) :
    maskOK (j.val+1) (firstLabel (j.val+1)) d = true := by
  have ha : (List.range 15).all (fun k => checkMask (k+1)) = true := patchAudit_passes
  have hj := List.all_eq_true.mp ha j.val (List.mem_range.mpr j.isLt)
  have hindex : j.val + 1 - 1 = j.val := by omega
  simpa only [checkMask, hindex, hd] using hj

private theorem patchEntry_valid (j : Fin 15) {d : MaskData} (hd : maskTable[j.val]? = some d)
    (p : Nat) (hp : p < d.patches.size) :
    patchOK (j.val+1) (firstLabel (j.val+1)) p d = true := by
  have ha := maskEntry_valid j hd
  simp only [maskOK, Bool.and_eq_true] at ha
  exact List.all_eq_true.mp ha.2 p (List.mem_range.mpr hp)

/-- Every listed occupied patch contains its displayed real sample. -/
theorem occupiedPatch_mem (j : Fin 15) {d : MaskData} (hd : maskTable[j.val]? = some d)
    {p k : Nat} {s : Sample} (hp : p < d.patches.size)
    (he : d.patches[p]? = some (.occupied k s)) :
    s.toPoint ∈ cell (patchRows (j.val+1) p) := by
  have ha := patchEntry_valid j hd p hp
  simp only [patchOK, he, Bool.and_eq_true] at ha
  apply sampled_mem
  tauto

/-- Every listed empty patch has empty real solution set. -/
theorem emptyPatch_eq_empty (j : Fin 15) {d : MaskData} (hd : maskTable[j.val]? = some d)
    {p c : Nat} (hp : p < d.patches.size) (he : d.patches[p]? = some (.empty c)) :
    cell (patchRows (j.val+1) p) = ∅ := by
  have ha := patchEntry_valid j hd p hp
  apply blocked_empty (i := c)
  simpa only [patchOK, he] using ha

/-- The supplied joins give genuine intersections of the two real patches. -/
theorem joinEntry_mem (j : Fin 15) {d : MaskData} (hd : maskTable[j.val]? = some d)
    {e : Join} (he : e ∈ d.joins) :
    e.sample.toPoint ∈ cell (patchRows (j.val+1) e.left) ∩ cell (patchRows (j.val+1) e.right) := by
  have ha := maskEntry_valid j hd
  simp only [maskOK, Bool.and_eq_true] at ha
  have hj := List.all_eq_true.mp ha.1.2 e he
  simp only [joinOK, Bool.and_eq_true] at hj
  rw [← cell_append]
  exact sampled_mem hj.2

/-- The supplied cuts separate the two real patches. -/
theorem cutEntry_disjoint (j : Fin 15) {d : MaskData} (hd : maskTable[j.val]? = some d)
    {e : Cut} (he : e ∈ d.cuts) :
    Disjoint (cell (patchRows (j.val+1) e.left)) (cell (patchRows (j.val+1) e.right)) := by
  have ha := maskEntry_valid j hd
  simp only [maskOK, Bool.and_eq_true] at ha
  have hc := List.all_eq_true.mp ha.1.1.2 e he
  simp only [cutOK, Bool.and_eq_true] at hc
  rw [Set.disjoint_iff_inter_eq_empty, ← cell_append]
  exact blocked_empty hc.2

end
end CubeRegions.Four.Certificate
