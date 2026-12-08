module

public import CubeRegions.Defs

/-! A connected-component test for covers by open, preconnected patches. -/

@[expose] public section

namespace CubeRegions.Four

open Set

variable {ι X : Type} [TopologicalSpace X]

/-- A chain of open patches, with a common point at each step. -/
inductive OverlapChain (P : ι → Set X) (i : ι) : ι → Prop
  | start : OverlapChain P i i
  | step {j k} : OverlapChain P i j → (P j ∩ P k).Nonempty → OverlapChain P i k

/-- The component of a point in an open patch is the union of the patches
reachable from it in the overlap graph. No finiteness assumption is needed. -/
theorem component_eq_reachable (P : ι → Set X) (hopen : ∀ i, IsOpen (P i))
    (hconn : ∀ i, IsPreconnected (P i)) {i : ι} {x : X} (hx : x ∈ P i) :
    connectedComponentIn (⋃ j, P j) x = ⋃ j, ⋃ (_ : OverlapChain P i j), P j := by
  classical
  let W := ⋃ j, P j
  let A := ⋃ j, ⋃ (_ : OverlapChain P i j), P j
  let B := ⋃ j, ⋃ (_ : ¬ OverlapChain P i j), P j
  have memA {y : X} : y ∈ A ↔ ∃ j, OverlapChain P i j ∧ y ∈ P j := by simp [A]
  have memB {y : X} : y ∈ B ↔ ∃ j, ¬ OverlapChain P i j ∧ y ∈ P j := by simp [B]
  have hxW : x ∈ W := mem_iUnion.mpr ⟨i, hx⟩
  apply Subset.antisymm
  · have hA : IsOpen A := isOpen_iUnion fun j => isOpen_iUnion fun _ => hopen j
    have hB : IsOpen B := isOpen_iUnion fun j => isOpen_iUnion fun _ => hopen j
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB
    · apply Set.disjoint_left.mpr
      intro y ha hb
      obtain ⟨j, hj, hyj⟩ := memA.mp ha
      obtain ⟨k, hk, hyk⟩ := memB.mp hb
      exact hk (hj.step ⟨y, hyj, hyk⟩)
    · apply (connectedComponentIn_subset W x).trans
      intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      by_cases hr : OverlapChain P i j
      · exact Or.inl (memA.mpr ⟨j, hr, hj⟩)
      · exact Or.inr (memB.mpr ⟨j, hr, hj⟩)
    · exact ⟨x, mem_connectedComponentIn hxW, memA.mpr ⟨i, .start, hx⟩⟩
  · have reachable {j : ι} (h : OverlapChain P i j) : P j ⊆ connectedComponentIn W x := by
      induction h with
      | start => exact (hconn i).subset_connectedComponentIn hx (subset_iUnion P i)
      | @step j k _ hmeet ih =>
        obtain ⟨z, hzj, hzk⟩ := hmeet
        have eq := connectedComponentIn_eq (ih hzj)
        rw [eq]
        exact (hconn k).subset_connectedComponentIn hzk (subset_iUnion P k)
    intro y hy
    obtain ⟨j, hj, hyj⟩ := memA.mp hy
    exact reachable hj hyj

end CubeRegions.Four
