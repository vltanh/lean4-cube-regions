module

public import ThreeCube.SingleBoundary
public import ThreeCube.MayerVietorisRank
public import ThreeCube.UpperGeometry

/-! Supplemental homological argument for arbitrary six-facet polytopes.
The comparison entry for cubes uses the independent elementary proof. The
topological inputs of the stronger polyhedron theorem are explicit here. -/

@[expose] public section

namespace ThreeCube

noncomputable section

/-- Finite unions and intersections of the polyhedral surfaces in the problem.
Every such set admits a finite triangulation compatible with its constituents. -/
inductive SurfaceComplex : Set Point → Prop where
  | boundary (P : Polyhedron) : SurfaceComplex (frontier P.carrier)
  | union {S T} : SurfaceComplex S → SurfaceComplex T → SurfaceComplex (S ∪ T)
  | inter {S T} : SurfaceComplex S → SurfaceComplex T → SurfaceComplex (S ∩ T)

/-- Topological inputs for the stronger polyhedron result in the manuscript.
The cube maximum has no parameter of this type. -/
structure PolyhedralTopology where
  ambient : ∀ {S : Set Point}, SurfaceComplex S →
    Cardinal.mk (BoundedRegion S) = (betti 2 S : Cardinal)
  pair : ∀ (A B : Polyhedron), (interior A.carrier ∩ interior B.carrier).Nonempty →
    betti 1 (frontier A.carrier ∩ frontier B.carrier) =
      Nat.card (ConnectedComponents (pairPatches A B)) - 1
  mv : ∀ {S T : Set Point}, SurfaceComplex S → SurfaceComplex T → ∀ n : ℕ,
    n ≤ 1 → Nonempty (MVFragment n S T)

/-- A single boundary has exactly one bounded complementary region. -/
theorem boundary_betti_two (top : PolyhedralTopology) (P : Polyhedron) : betti 2 (frontier P.carrier) = 1 := by
  have h : (betti 2 (frontier P.carrier) : Cardinal) = 1 :=
    (top.ambient (.boundary P)).symm.trans P.boundedRegion_frontier_card
  exact_mod_cast h

theorem pair_alexander (top : PolyhedralTopology) (A B : Polyhedron) :
    betti 1 (frontier A.carrier ∩ frontier B.carrier) =
      Nat.card (ConnectedComponents (pairPatches A B)) - 1 := by
  by_cases h : (interior A.carrier ∩ interior B.carrier).Nonempty
  · exact top.pair A B h
  · exact pair_alexander_of_disjoint_interiors A B h

/-- Assign each component a covering set containing its chosen point.
Preconnectedness ensures that distinct components receive distinct labels. -/
private theorem components_le_preconnected_cover {ι : Type} (S : Set Point)
    (U : ι → Set Point) (cover : S = ⋃ i, U i) (hU : ∀ i, IsPreconnected (U i)) :
    Cardinal.mk (ConnectedComponents S) ≤ Cardinal.mk ι := by
  classical
  let repr (c : ConnectedComponents S) : S := (ConnectedComponents.surjective_coe c).choose
  have repr_mk (c : ConnectedComponents S) : ConnectedComponents.mk (repr c) = c :=
    (ConnectedComponents.surjective_coe c).choose_spec
  have hit (c : ConnectedComponents S) : ∃ i, (repr c).val ∈ U i := by
    exact Set.mem_iUnion.mp (cover.le (repr c).property)
  let label (c : ConnectedComponents S) : ι := (hit c).choose
  have covers (c : ConnectedComponents S) : (repr c).val ∈ U (label c) := (hit c).choose_spec
  have inside (i : ι) : U i ⊆ S := (Set.subset_iUnion U i).trans cover.ge
  apply Cardinal.mk_le_of_injective (f := label)
  intro c d hcd
  have hc : (repr c).val ∈ U (label d) := hcd ▸ covers c
  have hcomp : (repr c).val ∈ connectedComponentIn S (repr d).val :=
    (hU (label d)).subset_connectedComponentIn (covers d) (inside _) hc
  rw [connectedComponentIn_eq_image (repr d).property] at hcomp
  obtain ⟨z, hz, hzval⟩ := hcomp
  have heq : z = repr c := Subtype.ext hzval
  have hmem : repr c ∈ connectedComponent (repr d) := heq ▸ hz
  exact (repr_mk c).symm.trans ((ConnectedComponents.coe_eq_coe'.2 hmem).trans (repr_mk d))

/-- Explicit finite convex cover of every surface expression. At an intersection
take pairwise intersections of the covering pieces. -/
private theorem SurfaceComplex.finite_convex_cover {S : Set Point} (h : SurfaceComplex S) :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set Point),
      (S = ⋃ i, U i) ∧ ∀ i, Convex ℝ (U i) := by
  induction h with
  | boundary P => exact ⟨Fin 6, inferInstance, P.facet, P.frontier_eq_iUnion_facet, P.convex_facet⟩
  | union _ _ hS hT =>
    obtain ⟨ι, finι, U, rfl, hU⟩ := hS
    obtain ⟨κ, finκ, V, rfl, hV⟩ := hT
    letI := finι
    letI := finκ
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U V, ?_, ?_⟩
    · ext x
      constructor
      · rintro (hx | hx)
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨.inl i, hi⟩
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨.inr j, hj⟩
      · intro hx
        obtain ⟨i | j, h⟩ := Set.mem_iUnion.mp hx
        · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)
    · rintro (i | j)
      · exact hU i
      · exact hV j
  | inter _ _ hS hT =>
    obtain ⟨ι, finι, U, rfl, hU⟩ := hS
    obtain ⟨κ, finκ, V, rfl, hV⟩ := hT
    letI := finι
    letI := finκ
    refine ⟨ι × κ, inferInstance, fun p => U p.1 ∩ V p.2, ?_, fun p => (hU _).inter (hV _)⟩
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨(i,j), hi, hj⟩
    · intro hx
      obtain ⟨⟨i,j⟩, hi,hj⟩ := Set.mem_iUnion.mp hx
      exact ⟨Set.mem_iUnion.mpr ⟨i,hi⟩, Set.mem_iUnion.mpr ⟨j,hj⟩⟩

theorem SurfaceComplex.finite_components {S : Set Point} (h : SurfaceComplex S) :
    Finite (ConnectedComponents S) := by
  obtain ⟨ι, hι, U, he, hc⟩ := h.finite_convex_cover
  letI := hι
  have hm := components_le_preconnected_cover S U he (fun i => (hc i).isPreconnected)
  exact Cardinal.mk_lt_aleph0_iff.mp (hm.trans_lt Cardinal.mk_lt_aleph0)


private def patch (A B : Polyhedron) : Fin 6 ⊕ Fin 6 → Set Point
  | .inl i => A.facet i ∩ interior B.carrier
  | .inr i => B.facet i ∩ interior A.carrier

private theorem pair_patch_cover (A B : Polyhedron) : pairPatches A B = ⋃ i, patch A B i := by
  ext x
  constructor
  · rintro (⟨hA, hB⟩ | ⟨hB, hA⟩)
    · rw [A.frontier_eq_iUnion_facet] at hA
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hA
      exact Set.mem_iUnion.mpr ⟨.inl i, hi, hB⟩
    · rw [B.frontier_eq_iUnion_facet] at hB
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hB
      exact Set.mem_iUnion.mpr ⟨.inr i, hi, hA⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    cases i with
    | inl i =>
      exact Or.inl ⟨A.facet_subset_frontier i hi.1, hi.2⟩
    | inr i =>
      exact Or.inr ⟨B.facet_subset_frontier i hi.1, hi.2⟩

/-- Each of the twelve patches is convex, including any empty patches. -/
theorem pair_patch_component_bound (A B : Polyhedron) :
    Cardinal.mk (ConnectedComponents (pairPatches A B)) ≤ 12 := by
  calc
    _ ≤ Cardinal.mk (Fin 6 ⊕ Fin 6) := by
      apply components_le_preconnected_cover _ (patch A B) (pair_patch_cover A B)
      rintro (i | i)
      · exact ((A.convex_facet i).inter B.convex_carrier.interior).isPreconnected
      · exact ((B.convex_facet i).inter A.convex_carrier.interior).isPreconnected
    _ = 12 := by norm_num [Cardinal.mk_fintype]

private theorem nat_card_le_of_mk_le {α : Type} {n : ℕ} (h : Cardinal.mk α ≤ (n : Cardinal)) :
    Nat.card α ≤ n := by
  simpa [Nat.card] using Cardinal.toNat_le_toNat h Cardinal.natCast_lt_aleph0

theorem pair_betti_one_le (top : PolyhedralTopology) (A B : Polyhedron) :
    betti 1 (frontier A.carrier ∩ frontier B.carrier) ≤ 11 := by
  rw [pair_alexander top]
  have h := nat_card_le_of_mk_le (n := 12) (pair_patch_component_bound A B)
  omega

/-- At most 67 bounded complementary components for three full-dimensional
compact convex polyhedra presented by six halfspaces each. -/
theorem polyhedra_upper_bound_of_topology (top : PolyhedralTopology) (A B C : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier)) ≤ 67 := by
  let S := frontier A.carrier
  let T := frontier B.carrier
  let U := frontier C.carrier
  have hS : SurfaceComplex S := .boundary A
  have hT : SurfaceComplex T := .boundary B
  have hU : SurfaceComplex U := .boundary C
  have hAC : SurfaceComplex (S ∩ U) := .inter hS hU
  have hBC : SurfaceComplex (T ∩ U) := .inter hT hU
  have triple_eq : (S ∩ U) ∩ (T ∩ U) = tripleBoundary A B C := by
    ext x
    simp only [S, T, U, tripleBoundary, Set.mem_inter_iff]
    tauto
  have split : (S ∪ T) ∩ U = (S ∩ U) ∪ (T ∩ U) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    tauto
  have hTriple := nat_card_le_of_mk_le (n := 32) (tripleBoundary_component_bound A B C)
  letI : Finite (ConnectedComponents ((S ∩ U) ∩ (T ∩ U))) :=
    (SurfaceComplex.inter hAC hBC).finite_components
  have h1 := (top.mv hAC hBC 0 (by decide)).some.rank_one
  rw [triple_eq, ← split] at h1
  have hAB : betti 1 (S ∩ T) ≤ 11 := pair_betti_one_le top A B
  have hAC1 : betti 1 (S ∩ U) ≤ 11 := pair_betti_one_le top A C
  have hBC1 : betti 1 (T ∩ U) ≤ 11 := pair_betti_one_le top B C
  have h2AB := (top.mv hS hT 1 (by decide)).some.rank_two
  have h2ABC := (top.mv (SurfaceComplex.union hS hT) hU 1 (by decide)).some.rank_two
  have ha : betti 2 S = 1 := boundary_betti_two top A
  have hb : betti 2 T = 1 := boundary_betti_two top B
  have hc : betti 2 U = 1 := boundary_betti_two top C
  have hbound : betti 2 ((S ∪ T) ∪ U) ≤ 67 := by omega
  change Cardinal.mk (BoundedRegion ((S ∪ T) ∪ U)) ≤ 67
  rw [top.ambient (.union (.union hS hT) hU)]
  exact_mod_cast hbound

end

end ThreeCube
