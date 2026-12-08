import CubeRegions.Three.Polytope.RegionBound

/-! Uncompiled four-body draft, separate from the checked three-body library.
The topology hypotheses are precisely the existing PolyhedralTopology inputs.
The geometric contact lemmas and rational record count are not formalized here. -/

namespace CubeRegions.Four

open Set
noncomputable section

def surfacesFour (A B C D : Set Point) : Set Point :=
  surfaces A B C ∪ frontier D

private abbrev wall (P : Polyhedron) := frontier P.carrier
private abbrev trace (P Q : Polyhedron) := wall P ∩ wall Q
private abbrev countComp (X : Set Point) := Nat.card (ConnectedComponents X)

private theorem comp_union_le (X Y : Set Point) :
    Cardinal.mk (ConnectedComponents ↥(X ∪ Y)) ≤
      Cardinal.mk (ConnectedComponents X) + Cardinal.mk (ConnectedComponents Y) := by
  let f : X → ↥(X ∪ Y) := Set.inclusion subset_union_left
  let g : Y → ↥(X ∪ Y) := Set.inclusion subset_union_right
  have hf : Continuous f := continuous_inclusion _
  have hg : Continuous g := continuous_inclusion _
  let F : ConnectedComponents X ⊕ ConnectedComponents Y → ConnectedComponents ↥(X ∪ Y) :=
    Sum.elim hf.connectedComponentsMap hg.connectedComponentsMap
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rcases x.property with hx | hy
    · exact ⟨.inl (ConnectedComponents.mk ⟨x.val, hx⟩), rfl⟩
    · exact ⟨.inr (ConnectedComponents.mk ⟨x.val, hy⟩), rfl⟩
  simpa only [Cardinal.mk_sum] using Cardinal.mk_le_of_surjective hsurj

private theorem nat_card_le {X : Set Point} {n : ℕ}
    (h : Cardinal.mk (ConnectedComponents X) ≤ (n : Cardinal)) :
    countComp X ≤ n := by
  have h' := Cardinal.toNat_le_toNat h Cardinal.natCast_lt_aleph0
  rwa [Cardinal.toNat_natCast] at h'

private theorem mv1 (top : PolyhedralTopology) {X Y : Set Point}
    (hx : SurfaceComplex X) (hy : SurfaceComplex Y) :
    betti 1 (X ∪ Y) ≤ betti 1 X + betti 1 Y + (countComp (X ∩ Y) - 1) := by
  letI : Finite (ConnectedComponents ↥(X ∩ Y)) :=
    (SurfaceComplex.inter hx hy).finite_components
  exact (top.mv hx hy 0 (by decide)).some.rank_one

private theorem mv2 (top : PolyhedralTopology) {X Y : Set Point}
    (hx : SurfaceComplex X) (hy : SurfaceComplex Y) :
    betti 2 (X ∪ Y) ≤ betti 2 X + betti 2 Y + betti 1 (X ∩ Y) :=
  (top.mv hx hy 1 (by decide)).some.rank_two

/-- Order-sensitive four-surface bound. Natural subtraction covers empty traces. -/
theorem polyhedra_four_chain (top : PolyhedralTopology) (A B C D : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfacesFour A.carrier B.carrier C.carrier D.carrier)) ≤
      ((4 + betti 1 (trace A B) + betti 1 (trace A C) + betti 1 (trace B C) +
          betti 1 (trace A D) + betti 1 (trace B D) + betti 1 (trace C D) +
          (countComp (tripleBoundary A B C) - 1) +
          (countComp (tripleBoundary A B D) - 1) +
          (countComp (tripleBoundary A C D ∪ tripleBoundary B C D) - 1) : ℕ) :
        Cardinal) := by
  have a : SurfaceComplex (wall A) := .boundary A
  have b : SurfaceComplex (wall B) := .boundary B
  have c : SurfaceComplex (wall C) := .boundary C
  have d : SurfaceComplex (wall D) := .boundary D
  have ac : SurfaceComplex (trace A C) := .inter a c
  have bc : SurfaceComplex (trace B C) := .inter b c
  have ad : SurfaceComplex (trace A D) := .inter a d
  have bd : SurfaceComplex (trace B D) := .inter b d
  have cd : SurfaceComplex (trace C D) := .inter c d
  have eC : (wall A ∪ wall B) ∩ wall C = trace A C ∪ trace B C := by
    ext x
    simp only [mem_inter_iff, mem_union]
    tauto
  have eD : ((wall A ∪ wall B) ∪ wall C) ∩ wall D =
      (trace A D ∪ trace B D) ∪ trace C D := by
    ext x
    simp only [mem_inter_iff, mem_union]
    tauto
  have tC : trace A C ∩ trace B C = tripleBoundary A B C := by
    ext x
    simp only [tripleBoundary, mem_inter_iff]
    tauto
  have tD : trace A D ∩ trace B D = tripleBoundary A B D := by
    ext x
    simp only [tripleBoundary, mem_inter_iff]
    tauto
  have tDD : (trace A D ∪ trace B D) ∩ trace C D =
      tripleBoundary A C D ∪ tripleBoundary B C D := by
    ext x
    simp only [tripleBoundary, mem_inter_iff, mem_union]
    tauto
  have rC := mv1 top ac bc
  rw [tC, ← eC] at rC
  have rD := mv1 top ad bd
  rw [tD] at rD
  have rDD := mv1 top (.union ad bd) cd
  rw [tDD, ← eD] at rDD
  have hAB := mv2 top a b
  have hABC := mv2 top (.union a b) c
  have hABCD := mv2 top (.union (.union a b) c) d
  have sA := boundary_betti_two top A
  have sB := boundary_betti_two top B
  have sC := boundary_betti_two top C
  have sD := boundary_betti_two top D
  change Cardinal.mk (BoundedRegion (((wall A ∪ wall B) ∪ wall C) ∪ wall D)) ≤ _
  rw [top.ambient (.union (.union (.union a b) c) d)]
  have hNat : betti 2 (((wall A ∪ wall B) ∪ wall C) ∪ wall D) ≤
      4 + betti 1 (trace A B) + betti 1 (trace A C) + betti 1 (trace B C) +
      betti 1 (trace A D) + betti 1 (trace B D) + betti 1 (trace C D) +
      (countComp (tripleBoundary A B C) - 1) +
      (countComp (tripleBoundary A B D) - 1) +
      (countComp (tripleBoundary A C D ∪ tripleBoundary B C D) - 1) := by omega
  exact_mod_cast hNat

/-- The unrestricted 195 cap, conditional only on the named standard topology inputs. -/
theorem polyhedra_four_upper_bound (top : PolyhedralTopology) (A B C D : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfacesFour A.carrier B.carrier C.carrier D.carrier)) ≤ 195 := by
  have hAB := pair_betti_one_le top A B
  have hAC := pair_betti_one_le top A C
  have hBC := pair_betti_one_le top B C
  have hAD := pair_betti_one_le top A D
  have hBD := pair_betti_one_le top B D
  have hCD := pair_betti_one_le top C D
  have hABC := nat_card_le (n := 32) (tripleBoundary_component_bound A B C)
  have hABD := nat_card_le (n := 32) (tripleBoundary_component_bound A B D)
  have hUnion : Cardinal.mk (ConnectedComponents ↥(tripleBoundary A C D ∪ tripleBoundary B C D)) ≤ 64 := by
    calc
      _ ≤ Cardinal.mk (ConnectedComponents (tripleBoundary A C D)) +
          Cardinal.mk (ConnectedComponents (tripleBoundary B C D)) := comp_union_le _ _
      _ ≤ 32 + 32 := add_le_add (tripleBoundary_component_bound A C D)
          (tripleBoundary_component_bound B C D)
      _ = 64 := by norm_num
  have hCDU := nat_card_le (n := 64) hUnion
  refine (polyhedra_four_chain top A B C D).trans ?_
  have hNat : 4 + betti 1 (trace A B) + betti 1 (trace A C) + betti 1 (trace B C) +
      betti 1 (trace A D) + betti 1 (trace B D) + betti 1 (trace C D) +
      (countComp (tripleBoundary A B C) - 1) +
      (countComp (tripleBoundary A B D) - 1) +
      (countComp (tripleBoundary A C D ∪ tripleBoundary B C D) - 1) ≤ 195 := by omega
  exact_mod_cast hNat

theorem four_cube_upper_bound (top : PolyhedralTopology) (A B C D : Cube) :
    Cardinal.mk (BoundedRegion (surfacesFour A.carrier B.carrier C.carrier D.carrier)) ≤ 195 := by
  simpa only [Cube.toPolyhedron_carrier] using
    polyhedra_four_upper_bound top A.toPolyhedron B.toPolyhedron C.toPolyhedron D.toPolyhedron

/-- Arithmetic closing step of the deficit budget, once its geometric inputs
have been proved. This is not a statement that the inputs always hold. -/
theorem close_from_deficit (B D overlap : ℕ) (h : B + D + overlap ≤ 195)
    (hdef : 12 ≤ D + overlap) : B ≤ 183 := by omega

/-- If a configuration exceeds 183, its total deficit/overlap is at most 11. -/
theorem deficit_of_counterexample (B D overlap : ℕ) (h : B + D + overlap ≤ 195)
    (hB : 184 ≤ B) : D + overlap ≤ 11 := by omega

/-- Arithmetic consequence of the regular-pair bound of six instead of eleven. -/
theorem regular_pair_budget (B g : ℕ) (h : B + 5*g ≤ 195) (hB : 184 ≤ B) :
    g ≤ 2 := by omega

/-- Arithmetic consequence of six pair estimates beta <= 6 + contacts. -/
theorem contact_budget (B beta contacts : ℕ) (hB : 184 ≤ B)
    (h : B ≤ 129 + beta) (hc : beta ≤ 36 + contacts) : 19 ≤ contacts := by omega

end
end CubeRegions.Four
