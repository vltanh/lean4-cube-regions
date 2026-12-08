module

public import CubeRegions.Defs

/-! Turning a finite patch certificate into a count of bounded complementary components. -/

@[expose] public section

namespace CubeRegions.Four

open Set

/-- Each class of patches has a nonempty root meeting every other patch
in that class. Distinct classes are disjoint. The remaining open part
contains only points in unbounded components. -/
theorem card_of_rooted_cover {Tag Label : Type} (walls exterior : Set Point)
    (P : Tag → Set Point) (assign : Tag → Label → Prop) (root : Label → Tag)
    (hopen : ∀ t, IsOpen (P t)) (hconn : ∀ t, IsPreconnected (P t))
    (bounded : Bornology.IsBounded (⋃ t, P t)) (free : ∀ t, P t ⊆ wallsᶜ)
    (exteriorOpen : IsOpen exterior) (exteriorSep : ∀ t, Disjoint (P t) exterior)
    (escape : ∀ x ∈ exterior, ¬ Bornology.IsBounded (connectedComponentIn wallsᶜ x))
    (cover : ∀ x ∈ wallsᶜ, x ∈ exterior ∨ ∃ t i, assign t i ∧ x ∈ P t)
    (same : ∀ {s t i j}, assign s i → assign t j → (P s ∩ P t).Nonempty → i = j)
    (rootClass : ∀ i, assign (root i) i) (rootHit : ∀ i, (P (root i)).Nonempty)
    (join : ∀ {t i}, assign t i → (P t ∩ P (root i)).Nonempty) :
    Cardinal.mk (BoundedRegion walls) = Cardinal.mk Label := by
  classical
  let U (i : Label) := ⋃ t, ⋃ (_ : assign t i), P t
  have memU {i : Label} {x : Point} : x ∈ U i ↔ ∃ t, assign t i ∧ x ∈ P t := by simp [U]
  have openU (i : Label) : IsOpen (U i) := isOpen_iUnion fun t => isOpen_iUnion fun _ => hopen t
  have unique {x : Point} {i j : Label} (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
    obtain ⟨s, hs, hxs⟩ := memU.mp hi
    obtain ⟨t, ht, hxt⟩ := memU.mp hj
    exact same hs ht ⟨x, hxs, hxt⟩
  let pt (i : Label) := (rootHit i).choose
  have hit (i : Label) : pt i ∈ P (root i) := (rootHit i).choose_spec
  have hitU (i : Label) : pt i ∈ U i := memU.mpr ⟨root i, rootClass i, hit i⟩
  have hitFree (i : Label) : pt i ∈ wallsᶜ := free _ (hit i)
  have comp (i : Label) : connectedComponentIn wallsᶜ (pt i) = U i := by
    apply Subset.antisymm
    · let other := exterior ∪ ⋃ j : {j : Label // j ≠ i}, U j.val
      have ho : IsOpen other := exteriorOpen.union (isOpen_iUnion fun j => openU j.val)
      apply isPreconnected_connectedComponentIn.subset_left_of_subset_union (openU i) ho
      · apply Set.disjoint_left.mpr
        intro x hxi hxo
        rcases hxo with hx | hx
        · obtain ⟨t, _, ht⟩ := memU.mp hxi
          exact Set.disjoint_left.mp (exteriorSep t) ht hx
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          exact j.property (unique hj hxi)
      · intro x hx
        rcases cover x (connectedComponentIn_subset _ _ hx) with hout | ⟨t, j, hclass, hp⟩
        · exact Or.inr (Or.inl hout)
        · have hj := memU.mpr ⟨t, hclass, hp⟩
          by_cases he : j = i
          · exact Or.inl (he ▸ hj)
          · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩))
      · exact ⟨pt i, mem_connectedComponentIn (hitFree i), hitU i⟩
    · intro x hx
      obtain ⟨t, hclass, ht⟩ := memU.mp hx
      obtain ⟨z, hzt, hzr⟩ := join hclass
      have hz := (hconn (root i)).subset_connectedComponentIn (hit i) (free _) hzr
      rw [connectedComponentIn_eq hz]
      exact (hconn t).subset_connectedComponentIn hzt (free _) ht
  let region (i : Label) : BoundedRegion walls :=
    ⟨U i, ⟨⟨pt i, hitFree i, (comp i).symm⟩, bounded.subset (by
      intro x hx
      obtain ⟨t, _, ht⟩ := memU.mp hx
      exact mem_iUnion.mpr ⟨t, ht⟩)⟩⟩
  have hinj : Function.Injective region := by
    intro i j h
    have he : U i = U j := congrArg Subtype.val h
    exact unique (hitU i) (he ▸ hitU i)
  have hsurj : Function.Surjective region := by
    intro D
    obtain ⟨⟨x, hx, he⟩, hb⟩ := D.property
    rcases cover x hx with hout | ⟨t, i, hi, ht⟩
    · exact False.elim (escape x hout (he ▸ hb))
    · have hxi : x ∈ connectedComponentIn wallsᶜ (pt i) := (comp i).symm ▸ memU.mpr ⟨t, hi, ht⟩
      exact ⟨i, Subtype.ext ((comp i).symm.trans ((connectedComponentIn_eq hxi).trans he.symm))⟩
  exact (Cardinal.mk_congr (Equiv.ofBijective region ⟨hinj, hsurj⟩)).symm

end CubeRegions.Four
