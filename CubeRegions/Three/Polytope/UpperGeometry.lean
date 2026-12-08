module

public import CubeRegions.Common.Polyhedron
public import CubeRegions.Common.SeparatingHeight

/-! Count the vertices by extremal supporting-plane slots and use them to
bound the number of components of the triple boundary. -/

@[expose] public section

namespace CubeRegions

noncomputable section
open Set

def tripleBoundary (A B C : Polyhedron) : Set Point :=
  frontier A.carrier ∩ frontier B.carrier ∩ frontier C.carrier

def commonSolid (A B C : Polyhedron) : Set Point :=
  A.carrier ∩ B.carrier ∩ C.carrier

open scoped BigOperators

/-- At a vertex of a finite halfspace intersection the active equations have
trivial common kernel. An inactive inequality remains strict on a small
interval in either direction, so a nonzero kernel vector gives a segment
through the alleged extreme point. Compactness is unnecessary. -/
theorem active_normals_separate {ι : Type} [Finite ι] (p : ι → Halfspace)
    {K : Set Point} (hK : K = {x | ∀ i, x ∈ (p i).closedSide})
    {x : Point} (hx : x ∈ K.extremePoints ℝ) {v : Point}
    (hv : ∀ i, x ∈ (p i).plane → (p i).normal v = 0) : v = 0 := by
  classical
  have hmem := hx.1
  rw [hK] at hmem
  have feasible : ∀ i, (p i).normal x ≤ (p i).offset := hmem
  let inactive := {i : ι // (p i).normal x ≠ (p i).offset}
  let U : Set ℝ := ⋂ i : inactive, {t : ℝ | (p i.val).normal (x + t • v) < (p i.val).offset}
  have hopen : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((p i.val).normal.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))) continuous_const
  have hz : (0 : ℝ) ∈ U := by
    apply mem_iInter.mpr
    intro i
    change (p i.val).normal (x + (0 : ℝ) • v) < _
    simpa using lt_of_le_of_ne (feasible i.val) i.property
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hz
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have ht' : t < r := by dsimp [t]; linarith
  have localFeasible {a : ℝ} (ha : |a| < r) : x + a • v ∈ K := by
    rw [hK]
    intro i
    change (p i).normal (x + a • v) ≤ (p i).offset
    by_cases h : (p i).normal x = (p i).offset
    · simp [map_add, map_smul, h, hv i h]
    · have ha' : a ∈ Metric.ball (0 : ℝ) r := by simpa [Real.dist_eq] using ha
      have hi := mem_iInter.mp (hball ha') (⟨i, h⟩ : inactive)
      exact (show (p i).normal (x + a • v) < _ from hi).le
  have hp : x + t • v ∈ K := localFeasible (by rwa [abs_of_pos ht])
  have hm : x - t • v ∈ K := by
    simpa [sub_eq_add_neg] using
      (localFeasible (a := -t) (by rwa [abs_neg, abs_of_pos ht]))
  have he := hx.2 hp hm (mem_openSegment_add_sub (𝕜 := ℝ) x (t • v))
  have hv0 : t • v = 0 := by simpa using he
  exact (smul_eq_zero.mp hv0).resolve_left ht.ne'

/-- Choose three distinct active inequalities whose normals span the dual. -/
theorem vertex_has_normal_basis {ι : Type} [Fintype ι] (p : ι → Halfspace)
    {K : Set Point} (hK : K = {x | ∀ i, x ∈ (p i).closedSide})
    {x : Point} (hx : x ∈ K.extremePoints ℝ) :
    ∃ idx : Fin 3 → ι, Function.Injective idx ∧ (∀ j, x ∈ (p (idx j)).plane) ∧
      Submodule.span ℝ (range (fun j => (p (idx j)).normal.toLinearMap)) = ⊤ := by
  classical
  let active := {i : ι // x ∈ (p i).plane}
  let L : active → Module.Dual ℝ Point := fun i => (p i.val).normal.toLinearMap
  have htop : Submodule.span ℝ (range L) = ⊤ := by
    apply top_unique
    intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    have hz : v = 0 := active_normals_separate p hK hx (fun i hi =>
      (Submodule.mem_iInf _).mp hv (⟨i, hi⟩ : active))
    simp [hz]
  have hd : Module.finrank ℝ (Submodule.span ℝ (range L)) = 3 := by
    rw [htop]
    simp [Point]
  obtain ⟨b, hb, hspan, hind⟩ :
      ∃ b : Fin 3 → Module.Dual ℝ Point, (∀ j, b j ∈ range L) ∧
        Submodule.span ℝ (range b) = Submodule.span ℝ (range L) ∧ LinearIndependent ℝ b := by
    have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (range L)
    generalize hn : Module.finrank ℝ (Submodule.span ℝ (range L)) = n at h
    rw [hd] at hn
    subst n
    exact h
  choose k hk using hb
  let idx : Fin 3 → ι := fun j => (k j).val
  have hi : Function.Injective idx := by
    intro j l heq
    apply hind.injective
    have h : k j = k l := Subtype.ext heq
    rw [← hk j, ← hk l, h]
  refine ⟨idx, hi, fun j => (k j).property, ?_⟩
  have he : (fun j => (p (idx j)).normal.toLinearMap) = b := funext hk
  rw [he, hspan, htop]

/-- Three active defining planes uniquely determine each extreme point. -/
theorem vertex_has_defining_triple {ι : Type} [Fintype ι] (p : ι → Halfspace)
    {K : Set Point} (hK : K = {x | ∀ i, x ∈ (p i).closedSide})
    {x : Point} (hx : x ∈ K.extremePoints ℝ) :
    ∃ I : Finset ι, I.card = 3 ∧
      (∀ i ∈ I, x ∈ (p i).plane) ∧
      ∀ y : Point, (∀ i ∈ I, y ∈ (p i).plane) → y = x := by
  classical
  obtain ⟨idx, hi, hactive, htop⟩ := vertex_has_normal_basis p hK hx
  let I := Finset.univ.image idx
  refine ⟨I, ?_, ?_, ?_⟩
  · simpa [I] using (Finset.card_image_of_injective Finset.univ hi)
  · intro i hi'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi'
    exact hactive j
  · intro y hy
    let ev := Module.Dual.eval ℝ Point (y - x)
    have hall : Submodule.span ℝ (range (fun j => (p (idx j)).normal.toLinearMap)) ≤ LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro f ⟨j, rfl⟩
      apply LinearMap.mem_ker.mpr
      change (p (idx j)).normal (y - x) = 0
      have a := hy (idx j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have c := hactive j
      change (p (idx j)).normal y = _ at a
      change (p (idx j)).normal x = _ at c
      rw [map_sub, a, c, sub_self]
    rw [htop] at hall
    funext j
    have z := hall (show LinearMap.proj j ∈ (⊤ : Submodule ℝ (Module.Dual ℝ Point)) from
      Submodule.mem_top)
    change y j - x j = 0 at z
    exact sub_eq_zero.mp z

/-- Unconditional finite count, before using the sharper three-dimensional
incidence estimate. This works equally for empty and lower-dimensional solids. -/
theorem vertex_count_le_triples {ι : Type} [Fintype ι] (p : ι → Halfspace)
    {K : Set Point} (hK : K = {x | ∀ i, x ∈ (p i).closedSide}) :
    Cardinal.mk (K.extremePoints ℝ) ≤ ((Nat.choose (Fintype.card ι) 3 : ℕ) : Cardinal) := by
  classical
  let V := K.extremePoints ℝ
  have cert (x : V) := vertex_has_defining_triple p hK x.property
  let triples := (Finset.univ : Finset ι).powersetCard 3
  let code (x : V) : ↥triples :=
    ⟨(cert x).choose, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (cert x).choose_spec.1⟩⟩
  have hinj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply (cert y).choose_spec.2.2 x.val
    have hc : (cert x).choose = (cert y).choose := congrArg Subtype.val h
    rw [← hc]
    exact (cert x).choose_spec.2.1
  calc
    _ ≤ Cardinal.mk ↥triples := Cardinal.mk_le_of_injective hinj
    _ = _ := by simp [triples, Cardinal.mk_fintype]


/-- Among three real coefficients, two have a common weak sign. -/
private theorem discard_one_coefficient (c : Fin 3 → ℝ) :
    ∃ i : Fin 3, (∀ j, j ≠ i → 0 ≤ c j) ∨ (∀ j, j ≠ i → c j ≤ 0) := by
  have omit_iff (p : Fin 3 → Prop) :
      (p 1 ∧ p 2 → ∀ j, j ≠ 0 → p j) ∧
      (p 0 ∧ p 2 → ∀ j, j ≠ 1 → p j) ∧
      (p 0 ∧ p 1 → ∀ j, j ≠ 2 → p j) := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨ha, hb⟩ j hj <;>
      fin_cases j <;> first
      | exact (hj rfl).elim
      | exact ha
      | exact hb
  rcases omit_iff (0 ≤ c ·) with ⟨pos0, pos1, pos2⟩
  rcases omit_iff (c · ≤ 0) with ⟨neg0, neg1, neg2⟩
  by_cases h₀ : 0 ≤ c 0 <;> by_cases h₁ : 0 ≤ c 1 <;> by_cases h₂ : 0 ≤ c 2
  all_goals first
    | exact ⟨0, Or.inl (pos0 ⟨h₁, h₂⟩)⟩
    | exact ⟨1, Or.inl (pos1 ⟨h₀, h₂⟩)⟩
    | exact ⟨2, Or.inl (pos2 ⟨h₀, h₁⟩)⟩
    | exact ⟨0, Or.inr (neg0 ⟨le_of_not_ge h₁, le_of_not_ge h₂⟩)⟩
    | exact ⟨1, Or.inr (neg1 ⟨le_of_not_ge h₀, le_of_not_ge h₂⟩)⟩
    | exact ⟨2, Or.inr (neg2 ⟨le_of_not_ge h₀, le_of_not_ge h₁⟩)⟩

/-- Every extreme vertex minimizes or maximizes the chosen height on the
section cut out by at least one supporting plane. Expand the height in a
basis of three active normals and discard one coefficient. On that plane
its contribution vanishes and the other two slacks have a common sign. -/
private theorem vertex_is_face_extremum {ι : Type} [Fintype ι] (p : ι → Halfspace)
    {K : Set Point} (hK : K = {x | ∀ i, x ∈ (p i).closedSide})
    (L : Module.Dual ℝ Point) {x : Point} (hx : x ∈ K.extremePoints ℝ) :
    ∃ i, x ∈ (p i).plane ∧
      ((∀ y ∈ K, y ∈ (p i).plane → L y ≤ L x) ∨
       (∀ y ∈ K, y ∈ (p i).plane → L x ≤ L y)) := by
  classical
  obtain ⟨idx, _, active, ht⟩ := vertex_has_normal_basis p hK hx
  let b (j : Fin 3) := (p (idx j)).normal.toLinearMap
  have hL : L ∈ Submodule.span ℝ (range b) := ht.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hL
  obtain ⟨i, hi⟩ := discard_one_coefficient c
  refine ⟨idx i, active i, ?_⟩
  have diff (y : Point) : L y - L x = ∑ j, c j * b j (y-x) := by
    rw [← map_sub, ← hc]
    simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have neg (y : Point) (hy : y ∈ K) (j : Fin 3) : b j (y-x) ≤ 0 := by
    rw [hK] at hy
    change (p (idx j)).normal (y - x) ≤ 0
    have ha : (p (idx j)).normal x = _ := active j
    rw [map_sub, ha]
    exact sub_nonpos.mpr (hy (idx j))
  have zero (y : Point) (hy : y ∈ (p (idx i)).plane) : b i (y-x) = 0 := by
    change (p (idx i)).normal (y-x) = 0
    change (p (idx i)).normal y = _ at hy
    have ha : (p (idx i)).normal x = _ := active i
    rw [map_sub, hy, ha, sub_self]
  rcases hi with hi | hi
  · left
    intro y hy hi'
    apply sub_nonpos.mp
    rw [diff]
    apply Finset.sum_nonpos
    intro j _
    by_cases h : j = i
    · simp [h, zero y hi']
    · exact mul_nonpos_of_nonneg_of_nonpos (hi j h) (neg y hy j)
  · right
    intro y hy hi'
    apply sub_nonneg.mp
    rw [diff]
    apply Finset.sum_nonneg
    intro j _
    by_cases h : j = i
    · simp [h, zero y hi']
    · exact mul_nonneg_of_nonpos_of_nonpos (hi j h) (neg y hy j)

/-- If the finite halfspace intersection has at least two extreme points,
its number of extreme points plus four is at most twice the number of
inequalities. Two slots belong to each inequality (minimum and maximum of
a separating height). Every vertex occupies a slot, while each of the
global minimum and global maximum occupies at least three. -/
theorem vertex_slot_count {ι : Type} [Fintype ι] (p : ι → Halfspace)
    {K : Set Point} (hK : K = {x | ∀ i, x ∈ (p i).closedSide})
    (V : Finset Point) (hV : (V : Set Point) = K.extremePoints ℝ) (hsize : 1 < V.card) :
    V.card + 4 ≤ 2 * Fintype.card ι := by
  classical
  obtain ⟨L, hinj⟩ := exists_separating_height V
  have memV {x : Point} (hx : x ∈ V) : x ∈ K.extremePoints ℝ := hV ▸ hx
  have hn : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨lo, hlo, isLo⟩ := V.exists_min_image L hn
  obtain ⟨hi, hhi, isHi⟩ := V.exists_max_image L hn
  have hne : lo ≠ hi := by
    intro he
    have allEq (x : Point) (hx : x ∈ V) : x = lo := hinj hx hlo
      (le_antisymm (by simpa only [he] using isHi x hx) (isLo x hx))
    have h1 : V.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => (allEq a ha).trans (allEq b hb).symm
    omega
  let slots : Finset (ι × Bool) := Finset.univ
  let own (x : Point) (s : ι × Bool) : Prop :=
    x ∈ (p s.1).plane ∧ ∀ y ∈ V, y ∈ (p s.1).plane →
      if s.2 then L y ≤ L x else L x ≤ L y
  have one (x : Point) (hx : x ∈ V) : 1 ≤ (slots.bipartiteAbove own x).card := by
    obtain ⟨i, ha, h | h⟩ := vertex_is_face_extremum p hK L (memV hx)
    · apply Finset.card_pos.mpr
      refine ⟨(i,true), (Finset.mem_bipartiteAbove own).mpr ⟨Finset.mem_univ _, ha, ?_⟩⟩
      intro y hy hm
      exact h y (memV hy).1 hm
    · apply Finset.card_pos.mpr
      refine ⟨(i,false), (Finset.mem_bipartiteAbove own).mpr ⟨Finset.mem_univ _, ha, ?_⟩⟩
      intro y hy hm
      exact h y (memV hy).1 hm
  have three (x : Point) (hx : x ∈ V) (s : Bool)
      (h : ∀ y ∈ V, if s then L y ≤ L x else L x ≤ L y) :
      3 ≤ (slots.bipartiteAbove own x).card := by
    obtain ⟨idx, hidx, act, _⟩ := vertex_has_normal_basis p hK (memV hx)
    let f : Fin 3 → ι × Bool := fun j => (idx j, s)
    have hf : Function.Injective f := fun a b hab => hidx (congrArg Prod.fst hab)
    have hsub : Finset.univ.image f ⊆ slots.bipartiteAbove own x := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_bipartiteAbove own).mpr
        ⟨Finset.mem_univ _, act j, fun y hy _ => h y hy⟩
    have hcard := Finset.card_le_card hsub
    simpa only [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      using hcard
  have unique (s : ι × Bool) : (V.bipartiteBelow own s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haV, haP, haE⟩ := (Finset.mem_bipartiteBelow own).mp ha
    obtain ⟨hbV, hbP, hbE⟩ := (Finset.mem_bipartiteBelow own).mp hb
    have hab := haE b hbV hbP
    have hba := hbE a haV haP
    apply hinj haV hbV
    cases hs : s.2 <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at hab hba <;>
      exact le_antisymm (by assumption) (by assumption)
  let w (x : Point) : ℕ := 1 + (if x = lo then 2 else 0) + (if x = hi then 2 else 0)
  have charge (x : Point) (hx : x ∈ V) : w x ≤ (slots.bipartiteAbove own x).card := by
    by_cases hl : x = lo
    · subst x
      simpa [w, hne] using three lo hlo false isLo
    by_cases hh : x = hi
    · subst x
      simpa [w, hne.symm] using three hi hhi true isHi
    simpa [w, hl, hh] using one x hx
  calc
    V.card + 4 = ∑ x ∈ V, w x := by
      simp [w, Finset.sum_add_distrib, hlo, hhi]
    _ ≤ ∑ x ∈ V, (slots.bipartiteAbove own x).card := Finset.sum_le_sum charge
    _ = ∑ s ∈ slots, (V.bipartiteBelow own s).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow own
    _ ≤ ∑ _s ∈ slots, 1 := Finset.sum_le_sum fun s _ => unique s
    _ = 2 * Fintype.card ι := by simp [slots, mul_comm]

/-- The sharp 32-vertex estimate for at most 18 defining inequalities,
also covering lower-dimensional and empty intersections. -/
theorem halfspace_vertex_bound {ι : Type} [Fintype ι] (p : ι → Halfspace)
    (hn : Fintype.card ι ≤ 18) {K : Set Point}
    (hK : K = {x | ∀ i, x ∈ (p i).closedSide}) :
    Cardinal.mk (K.extremePoints ℝ) ≤ 32 := by
  classical
  have hf : (K.extremePoints ℝ).Finite := finite_coe_iff.mp <|
    Cardinal.mk_lt_aleph0_iff.mp
      ((vertex_count_le_triples p hK).trans_lt Cardinal.natCast_lt_aleph0)
  let V := hf.toFinset
  have hV : (V : Set Point) = K.extremePoints ℝ := hf.coe_toFinset
  have le32 : V.card ≤ 32 := by
    by_cases h : 1 < V.card
    · have slots := vertex_slot_count p hK V hV h
      omega
    · omega
  let : Fintype (K.extremePoints ℝ) := hf.fintype
  have hc : Fintype.card (K.extremePoints ℝ) = V.card := hf.card_toFinset.symm
  rw [Cardinal.mk_fintype, hc]
  exact_mod_cast le32


theorem commonSolid_vertex_bound (A B C : Polyhedron) :
    Cardinal.mk ((commonSolid A B C).extremePoints ℝ) ≤ 32 := by
  let planes : Fin 6 ⊕ (Fin 6 ⊕ Fin 6) → Halfspace :=
    Sum.elim A.constraints (Sum.elim B.constraints C.constraints)
  have heq : commonSolid A B C = {x | ∀ i, x ∈ (planes i).closedSide} := by
    ext x
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩ (i | (j | k))
      · exact ha i
      · exact hb j
      · exact hc k
    · exact fun h => ⟨⟨fun i => h (.inl i), fun j => h (.inr (.inl j))⟩,
        fun k => h (.inr (.inr k))⟩
  exact halfspace_vertex_bound planes (by norm_num) heq

/-- Every triple-boundary point is in the same component of that boundary as
some extreme point of the common solid. No transversality is needed. -/
theorem component_meets_vertex (A B C : Polyhedron) {x : Point} (hx : x ∈ tripleBoundary A B C) :
    ∃ v ∈ (commonSolid A B C).extremePoints ℝ, v ∈ connectedComponentIn (tripleBoundary A B C) x := by
  have ha := hx.1.1
  have hb := hx.1.2
  have hc := hx.2
  rw [A.frontier_eq_iUnion_facet] at ha
  rw [B.frontier_eq_iUnion_facet] at hb
  rw [C.frontier_eq_iUnion_facet] at hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  obtain ⟨k, hk⟩ := mem_iUnion.mp hc
  let K := commonSolid A B C
  let a := A.constraints i
  let b := B.constraints j
  let c := C.constraints k
  let F : Set Point := ((K ∩ a.plane) ∩ (K ∩ b.plane)) ∩ (K ∩ c.plane)
  have hxK : x ∈ K := ⟨⟨hi.1, hj.1⟩, hk.1⟩
  have hxF : x ∈ F := ⟨⟨⟨hxK, hi.2⟩, ⟨hxK, hj.2⟩⟩, ⟨hxK, hk.2⟩⟩
  have compactK : IsCompact K :=
    (A.compact_carrier.inter_right B.isClosed_carrier).inter_right C.isClosed_carrier
  have convexK : Convex ℝ K := (A.convex_carrier.inter B.convex_carrier).inter C.convex_carrier
  have closedK := compactK.isClosed
  have closedF : IsClosed F := ((closedK.inter a.isClosed_plane).inter
    (closedK.inter b.isClosed_plane)).inter (closedK.inter c.isClosed_plane)
  have compactF : IsCompact F := compactK.of_isClosed_subset closedF fun _ hz => hz.2.1
  have convexF : Convex ℝ F := ((convexK.inter a.convex_plane).inter
    (convexK.inter b.convex_plane)).inter (convexK.inter c.convex_plane)
  have extremeF : IsExtreme ℝ K F :=
    ((a.extreme_plane_section (fun y (hy : y ∈ K) => hy.1.1 i)).inter
      (b.extreme_plane_section (fun y (hy : y ∈ K) => hy.1.2 j))).inter
      (c.extreme_plane_section (fun y (hy : y ∈ K) => hy.2 k))
  have boundaryF : F ⊆ tripleBoundary A B C := by
    intro y hy
    have hyK : y ∈ K := hy.2.1
    exact ⟨⟨A.facet_subset_frontier i ⟨hyK.1.1, hy.1.1.2⟩,
      B.facet_subset_frontier j ⟨hyK.1.2, hy.1.2.2⟩⟩,
      C.facet_subset_frontier k ⟨hyK.2, hy.2.2⟩⟩
  obtain ⟨v, hv⟩ := compactF.extremePoints_nonempty ⟨x, hxF⟩
  exact ⟨v, extremeF.extremePoints_subset_extremePoints hv,
    convexF.isPreconnected.subset_connectedComponentIn hxF boundaryF (extremePoints_subset hv)⟩

theorem tripleBoundary_component_bound (A B C : Polyhedron) :
    Cardinal.mk (ConnectedComponents (tripleBoundary A B C)) ≤ 32 := by
  let T := tripleBoundary A B C
  let V := (commonSolid A B C).extremePoints ℝ
  let W : Set Point := V ∩ T
  let component : W → ConnectedComponents T := fun v => ConnectedComponents.mk ⟨v.1, v.2.2⟩
  have hsurj : Function.Surjective component := by
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    obtain ⟨v, hv, hvc⟩ := component_meets_vertex A B C x.property
    rw [connectedComponentIn_eq_image x.property] at hvc
    obtain ⟨y, hy, rfl⟩ := hvc
    refine ⟨⟨y.1, hv, y.2⟩, ?_⟩
    exact ConnectedComponents.coe_eq_coe'.mpr hy
  calc
    Cardinal.mk (ConnectedComponents T) ≤ Cardinal.mk W := Cardinal.mk_le_of_surjective hsurj
    _ ≤ Cardinal.mk V := Cardinal.mk_le_mk_of_subset inter_subset_left
    _ ≤ 32 := commonSolid_vertex_bound A B C

end
end CubeRegions
