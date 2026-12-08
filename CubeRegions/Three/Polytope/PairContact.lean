module

public import CubeRegions.Common.Polyhedron

/-! The touching and disjoint cases of the pair calculation. Positive-degree
singular homology of a convex set vanishes. If interiors are disjoint, the
common boundary is the convex intersection of the two solids. -/

@[expose] public section

namespace CubeRegions

noncomputable section

open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits AlgebraicTopology Set

abbrev rationalHomologyFunctor (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

abbrev rationalHomology (n : ℕ) (S : Set Point) : ModuleCat.{0} ℚ :=
  (rationalHomologyFunctor n).obj (TopCat.of S)

/-- Rational singular Betti number, used in the counting argument for finite polyhedra. -/
def betti (n : ℕ) (S : Set Point) : ℕ :=
  Module.finrank ℚ (rationalHomology n S)

/-- Outside their common boundary, the two pieces of the boundary of the overlap. -/
def pairPatches (A B : Polyhedron) : Set Point :=
  (frontier A.carrier ∩ interior B.carrier) ∪ (frontier B.carrier ∩ interior A.carrier)

/-- Positive-degree rational singular homology of any convex subset vanishes.
For a nonempty convex set, the identity is homotopic to a map through a point. -/
theorem betti_convex_succ (S : Set Point) (hS : Convex ℝ S) (n : ℕ) :
    betti (n+1) S = 0 := by
  let X := TopCat.of S
  let R := ModuleCat.of ℚ ℚ
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) (n+1)).obj R
  change Module.finrank ℚ (F.obj X : Type) = 0
  have hzero : IsZero (F.obj X) := by
    by_cases hn : S.Nonempty
    · let := hS.contractibleSpace hn
      obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic S
      let pt := TopCat.of Unit
      let f : X ⟶ pt := TopCat.ofHom (ContinuousMap.const S ())
      let g : pt ⟶ X := TopCat.ofHom (ContinuousMap.const Unit p)
      have hhom : TopCat.Homotopy (𝟙 X) (f ≫ g) := H
      have he : F.map (𝟙 X) = F.map (f ≫ g) :=
        hhom.congr_homologyMap_singularChainComplexFunctor R (n+1)
      have hpt : IsZero (F.obj pt) :=
        isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (ModuleCat.{0} ℚ) (n+1) R pt (Nat.succ_ne_zero n)
      apply (IsZero.iff_id_eq_zero _).mpr
      rw [F.map_id, F.map_comp, hpt.eq_zero_of_src (F.map g), comp_zero] at he
      exact he
    · have : IsEmpty S := ⟨fun s => hn ⟨s.val, s.property⟩⟩
      exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℚ) (n+1) R (TopCat.of S) (Nat.succ_ne_zero n)
  have : Subsingleton (F.obj X) := ModuleCat.isZero_iff_subsingleton.mp hzero
  exact Module.finrank_zero_of_subsingleton

private theorem no_interior_contact (A B : Polyhedron)
    (hd : ¬ (interior A.carrier ∩ interior B.carrier).Nonempty)
    {x : Point} (hA : x ∈ A.carrier) (hB : x ∈ interior B.carrier) : False := by
  have hx : x ∈ closure (interior A.carrier) := by
    rw [A.convex_carrier.closure_interior_eq_closure_of_nonempty_interior
      A.interior_nonempty, A.isClosed_carrier.closure_eq]
    exact hA
  obtain ⟨z, hzB, hzA⟩ := mem_closure_iff.mp hx (interior B.carrier) isOpen_interior hB
  exact hd ⟨z, hzA, hzB⟩

theorem pair_alexander_of_disjoint_interiors (A B : Polyhedron)
    (hd : ¬ (interior A.carrier ∩ interior B.carrier).Nonempty) :
    betti 1 (frontier A.carrier ∩ frontier B.carrier) =
      Nat.card (ConnectedComponents (pairPatches A B)) - 1 := by
  have hr : ¬ (interior B.carrier ∩ interior A.carrier).Nonempty := by
    rw [inter_comm]
    exact hd
  have htrace : frontier A.carrier ∩ frontier B.carrier = A.carrier ∩ B.carrier := by
    apply Subset.antisymm (inter_subset_inter A.isClosed_carrier.frontier_subset
      B.isClosed_carrier.frontier_subset)
    rintro x ⟨hA, hB⟩
    rw [A.isClosed_carrier.frontier_eq, B.isClosed_carrier.frontier_eq]
    exact ⟨⟨hA, no_interior_contact B A hr hB⟩, ⟨hB, no_interior_contact A B hd hA⟩⟩
  have : IsEmpty (pairPatches A B) := by
    refine ⟨fun x => ?_⟩
    rcases x.property with ⟨hf, hi⟩ | ⟨hf, hi⟩
    · exact no_interior_contact A B hd (A.isClosed_carrier.frontier_subset hf) hi
    · exact no_interior_contact B A hr (B.isClosed_carrier.frontier_subset hf) hi
  have : IsEmpty (ConnectedComponents (pairPatches A B)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  rw [htrace, Nat.card_of_isEmpty]
  exact betti_convex_succ _ (A.convex_carrier.inter B.convex_carrier) 0

end
end CubeRegions
