module

public import CubeRegions.Common.BoxGeometry

/-! Two inequalities on a three-dimensional box can be improved simultaneously
at an edge. Clip by the first inequality and maximize the second. An extreme
point of the maximizer face cannot have two free coordinates. -/

@[expose] public section

namespace CubeRegions.Elementary

noncomputable section

open Set

private theorem box_compact (r : ℝ) : IsCompact (box r) := by
  have he : box r = Icc (fun _ => -r) (fun _ => r) := by
    ext x
    exact ⟨fun h => ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩,
      fun h j => abs_le.mpr ⟨h.1 j, h.2 j⟩⟩
  rw [he]
  exact isCompact_Icc

/-- A nonzero vector supported on i,j in the kernel of a single functional. -/
private theorem two_axis_kernel (f : Point →L[ℝ] ℝ) (i j : Fin 3) (hij : i ≠ j) :
    ∃ d : Point, d ≠ 0 ∧ f d = 0 ∧ ∀ k, k ≠ i → k ≠ j → d k = 0 := by
  classical
  let axis (k : Fin 3) : Point := fun l => if l = k then 1 else 0
  by_cases h : f (axis i) = 0
  · refine ⟨axis i, ?_, h, ?_⟩
    · intro he
      have hh := congrFun he i
      simp [axis] at hh
    · intro k hk _
      simp [axis,hk]
  · let d := f (axis j) • axis i - f (axis i) • axis j
    refine ⟨d, ?_, ?_, ?_⟩
    · intro he
      have heq := congrFun he j
      apply h
      simpa [d,axis,hij.symm,smul_eq_mul] using heq
    · simp [d,smul_eq_mul, mul_comm]
    · intro k hki hkj
      simp [d,axis,hki,hkj]

/-- At an extreme point of a box cut by one halfspace, two coordinates cannot
both be strict. The line supported on those coordinates and in the kernel of
the cutting form can be followed for a short distance in both directions. -/
private theorem cannot_have_two_free {r c : ℝ} (f : Point →L[ℝ] ℝ) {y : Point}
    (hy : y ∈ (box r ∩ {z | c ≤ f z}).extremePoints ℝ)
    (i j : Fin 3) (hi : |y i| < r) (hj : |y j| < r) : i = j := by
  by_contra hij
  obtain ⟨d,hd,hfd,hrest⟩ := two_axis_kernel f i j hij
  let u (t : ℝ) : Point := y + t • d
  let U : Set ℝ := {t | |u t i| < r} ∩ {t | |u t j| < r}
  have hu : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen U :=
    (isOpen_lt ((continuous_apply i).comp hu).abs continuous_const).inter
      (isOpen_lt ((continuous_apply j).comp hu).abs continuous_const)
  have hzero : (0 : ℝ) ∈ U := by simpa [U,u] using And.intro hi hj
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have htball : t ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  have hntball : -t ∈ Metric.ball 0 ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg] using htball
  have hyK := (mem_extremePoints_iff_left.mp hy).1
  have feasible (s : ℝ) (hs : s ∈ U) : u s ∈ box r ∩ {z | c ≤ f z} := by
    constructor
    · intro k
      by_cases hki : k=i
      · exact hki.symm ▸ hs.1.le
      by_cases hkj : k=j
      · exact hkj.symm ▸ hs.2.le
      simpa [u, hrest k hki hkj] using hyK.1 k
    · simpa [u, map_add, map_smul, hfd] using hyK.2
  have hp : y+t • d ∈ box r ∩ {z | c ≤ f z} := feasible t (hball htball)
  have hn : y-t • d ∈ box r ∩ {z | c ≤ f z} := by
    simpa [u, neg_smul, sub_eq_add_neg] using feasible (-t) (hball hntball)
  have he := (mem_extremePoints_iff_left.mp hy).2 _ hp _ hn
    (mem_openSegment_add_sub (𝕜 := ℝ) y (t • d))
  have hz : t • d = 0 := by
    have hh : y + t • d = y + 0 := by simpa using he
    exact add_left_cancel hh
  exact (smul_ne_zero ht.ne' hd) hz

theorem exists_edgePoint_inequalities {r : ℝ} (_hr : 0 < r) (x : Point)
    (hx : ∀ j, |x j| ≤ r) (f g : Point →L[ℝ] ℝ) :
    ∃ (e : Edge) (t : ℝ), |t| ≤ r ∧
      f x ≤ f (edgePoint r e t) ∧ g x ≤ g (edgePoint r e t) := by
  classical
  let K := box r ∩ {z | f x ≤ f z}
  have hxK : x ∈ K := ⟨hx, show f x ≤ f x from le_rfl⟩
  have hK : IsCompact K := (box_compact r).inter_right (isClosed_le continuous_const f.continuous)
  let M := g.toExposed K
  have hM : IsExposed ℝ K M := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨m,hm,hmax⟩ := hK.exists_isMaxOn ⟨x,hxK⟩ g.continuous.continuousOn
  have hmM : m ∈ M := ⟨hm,isMaxOn_iff.mp hmax⟩
  obtain ⟨y,hy⟩ := (hM.isCompact hK).extremePoints_nonempty ⟨m,hmM⟩
  have hyM : y ∈ M := extremePoints_subset hy
  have hyK : y ∈ K.extremePoints ℝ := hM.isExtreme.extremePoints_subset_extremePoints hy
  have pick : ∃ i : Fin 3, ∀ j, j ≠ i → |y j| = r := by
    by_cases hfree : ∃ i, |y i| < r
    · obtain ⟨i,hi⟩ := hfree
      refine ⟨i, fun j hji => le_antisymm (hyM.1.1 j) ?_⟩
      exact le_of_not_gt fun hj => hji (cannot_have_two_free f hyK j i hj hi)
    · push Not at hfree
      exact ⟨0, fun j _ => le_antisymm (hyM.1.1 j) (hfree j)⟩
  obtain ⟨i,hi⟩ := pick
  obtain ⟨e,he⟩ := exists_edge_of_saturated y i hi
  refine ⟨e,y i,hyM.1.1 i, ?_⟩
  rw [he]
  exact ⟨hyM.1.2,hyM.2 x hxK⟩

end
end CubeRegions.Elementary
