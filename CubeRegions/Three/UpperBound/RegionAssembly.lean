module

public import CubeRegions.Three.UpperBound.ConvexCoverBound

/-! Counts the bounded regions by the membership of one point in the three
interiors. Each component with exactly one membership is covered by one
component of the corresponding stratum. The other bounded components are
covered by eighteen open convex patches and the common interior. -/

@[expose] public section

namespace CubeRegions.Elementary

noncomputable section

open Set

private theorem cover_from_components (S : Set Point) (n : ℕ)
    (h : Cardinal.mk (ConnectedComponents S) ≤ (n : Cardinal)) :
    ∃ U : Fin n → Set Point, (∀ k, IsPreconnected (U k)) ∧
      (∀ k, U k ⊆ S) ∧ ∀ x ∈ S, ∃ k, x ∈ U k := by
  classical
  have he : Nonempty (ConnectedComponents S ↪ Fin n) := (Cardinal.le_def _ _).mp (by simpa using h)
  let e := he.some
  let U (k : Fin n) : Set Point := Subtype.val '' {y : S | e (ConnectedComponents.mk y) = k}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro k
    rcases (U k).eq_empty_or_nonempty with hh | ⟨_,x,hx,rfl⟩
    · rw [hh]; exact isPreconnected_empty
    · change e (ConnectedComponents.mk x) = k at hx
      have heq : {y : S | e (ConnectedComponents.mk y) = k} = connectedComponent x := by
        ext y
        change e (ConnectedComponents.mk y) = k ↔ _
        rw [← hx, e.injective.eq_iff, ConnectedComponents.coe_eq_coe']
      have hu : U k = connectedComponentIn S x.val := by
        rw [connectedComponentIn_eq_image x.property]
        exact congrArg (fun H : Set S => Subtype.val '' H) heq
      rw [hu]
      exact isPreconnected_connectedComponentIn
  · rintro k _ ⟨y,_,rfl⟩
    exact y.property
  · intro x hx
    let y : S := ⟨x,hx⟩
    exact ⟨e (ConnectedComponents.mk y), y, rfl, rfl⟩

/-- The membership stratum with just the first solid interior. -/
def singleStratum (A B C : Polyhedron) : Set Point :=
  interior A.carrier ∩ B.carrierᶜ ∩ C.carrierᶜ

private def singlePiece (P : Fin 3 → Polyhedron) (i : Fin 3) : Set Point :=
  singleStratum (P i) (P (i+1)) (P (i+2))

private def doublePiece (P : Fin 3 → Polyhedron) (i : Fin 3) (j : Fin 6) : Set Point :=
  (interior (P (i+1)).carrier ∩ interior (P (i+2)).carrier) ∩
    {x | ((P i).constraints j).offset < ((P i).constraints j).normal x}

private def triplePiece (P : Fin 3 → Polyhedron) : Set Point := ⋂ i, interior (P i).carrier

private theorem double_convex (P : Fin 3 → Polyhedron) (i : Fin 3) (j : Fin 6) :
    Convex ℝ (doublePiece P i j) :=
  (((P (i+1)).convex_carrier.interior).inter (P (i+2)).convex_carrier.interior).inter
    (convex_halfSpace_gt ((P i).constraints j).normal.toLinearMap.isLinear _)

private theorem free_inside {A : Polyhedron} {x : Point} (h : x ∈ interior A.carrier) :
    x ∉ frontier A.carrier := by
  rw [A.isClosed_carrier.frontier_eq]
  exact fun hf => hf.2 h

private theorem free_outside {A : Polyhedron} {x : Point} (h : x ∉ A.carrier) :
    x ∉ frontier A.carrier := fun hf => h (A.isClosed_carrier.frontier_subset hf)

private theorem one_free (P : Fin 3 → Polyhedron) (i : Fin 3) :
    singlePiece P i ⊆ (ConvexCover.walls P)ᶜ := by
  rintro x ⟨⟨hi,hj⟩,hk⟩ hf
  obtain ⟨a,ha⟩ := mem_iUnion.mp hf
  fin_cases i <;> fin_cases a <;> first
    | exact free_inside hi ha | exact free_outside hj ha | exact free_outside hk ha

private theorem two_free (P : Fin 3 → Polyhedron) (i : Fin 3) (j : Fin 6) :
    doublePiece P i j ⊆ (ConvexCover.walls P)ᶜ := by
  rintro x ⟨⟨ha,hb⟩,hc⟩ hf
  change ((P i).constraints j).offset < ((P i).constraints j).normal x at hc
  have hout : x ∉ (P i).carrier := fun hp => (not_lt_of_ge (hp j)) hc
  obtain ⟨k,hk⟩ := mem_iUnion.mp hf
  fin_cases i <;> fin_cases k <;> first
    | exact free_inside ha hk | exact free_inside hb hk | exact free_outside hout hk

private abbrev Label := (Fin 3 × Fin 16) ⊕ ((Fin 3 × Fin 6) ⊕ Unit)

private theorem indexed_le_of_single_bounds (P : Fin 3 → Polyhedron)
    (h : ∀ i, Cardinal.mk (ConnectedComponents (singlePiece P i)) ≤ 16) :
    Cardinal.mk (BoundedRegion (ConvexCover.walls P)) ≤ 67 := by
  classical
  choose U hc hs hcov using fun i => cover_from_components (singlePiece P i) 16 (h i)
  let patch : Label → Set Point
    | .inl (i,k) => U i k
    | .inr (.inl (i,j)) => doublePiece P i j
    | .inr (.inr _) => triplePiece P
  have hconn (l : Label) : IsPreconnected (patch l) := by
    rcases l with ⟨i,k⟩ | ⟨i,j⟩ | u
    · exact hc i k
    · exact (double_convex P i j).isPreconnected
    · exact (convex_iInter fun i => (P i).convex_carrier.interior).isPreconnected
  have hfree (l : Label) : patch l ⊆ (ConvexCover.walls P)ᶜ := by
    rcases l with ⟨i,k⟩ | ⟨i,j⟩ | u
    · exact (hs i k).trans (one_free P i)
    · exact two_free P i j
    · intro x hx hf
      obtain ⟨i, hi⟩ := mem_iUnion.mp hf
      exact free_inside (mem_iInter.mp hx i) hi
  have hit (D : BoundedRegion (ConvexCover.walls P)) :
      ∃ l : Label, ∃ x ∈ patch l, D.val = connectedComponentIn (ConvexCover.walls P)ᶜ x := by
    obtain ⟨⟨x,hx,he⟩,hb⟩ := D.property
    have hout (i : Fin 3) (hn : x ∉ interior (P i).carrier) : x ∉ (P i).carrier := by
      intro hm
      apply hx
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [(P i).isClosed_carrier.frontier_eq]
      exact ⟨hm,hn⟩
    have chooseOne (i : Fin 3) (hp : x ∈ singlePiece P i) :
        ∃ l : Label, x ∈ patch l := by
      obtain ⟨k,hk⟩ := hcov i x hp
      exact ⟨.inl (i,k), hk⟩
    have chooseTwo (i : Fin 3) (hp : x ∉ interior (P i).carrier)
        (h1 : x ∈ interior (P (i+1)).carrier) (h2 : x ∈ interior (P (i+2)).carrier) :
        ∃ l : Label, x ∈ patch l := by
      obtain ⟨j,hj⟩ := ConvexCover.violated (hout i hp)
      exact ⟨.inr (.inl (i,j)), ⟨h1,h2⟩, hj⟩
    have hex : ∃ l : Label, x ∈ patch l := by
      by_cases a : x ∈ interior (P 0).carrier <;>
        by_cases b : x ∈ interior (P 1).carrier <;>
        by_cases c : x ∈ interior (P 2).carrier
      · exact ⟨.inr (.inr ()), mem_iInter.mpr (by intro i; fin_cases i <;> assumption)⟩
      · exact chooseTwo 2 c a b
      · exact chooseTwo 1 b c a
      · exact chooseOne 0 ⟨⟨a,hout 1 b⟩,hout 2 c⟩
      · exact chooseTwo 0 a b c
      · exact chooseOne 1 ⟨⟨b,hout 2 c⟩,hout 0 a⟩
      · exact chooseOne 2 ⟨⟨c,hout 0 a⟩,hout 1 b⟩
      · exfalso
        apply ConvexCover.exterior_unbounded P (x := x) _ (he ▸ hb)
        intro i
        apply hout i
        fin_cases i <;> assumption
    obtain ⟨l,hl⟩ := hex
    exact ⟨l,x,hl,he⟩
  let key (D : BoundedRegion (ConvexCover.walls P)) : Label := (hit D).choose
  have marked (D : BoundedRegion (ConvexCover.walls P)) :
      ∃ x ∈ patch (key D), D.val = connectedComponentIn (ConvexCover.walls P)ᶜ x :=
    (hit D).choose_spec
  have hinj : Function.Injective key := by
    intro D E hde
    obtain ⟨x,hx,hd⟩ := marked D
    obtain ⟨y,hy,he⟩ := marked E
    rw [← hde] at hy
    have hmem := (hconn (key D)).subset_connectedComponentIn hx (hfree (key D)) hy
    exact Subtype.ext (hd.trans ((connectedComponentIn_eq hmem).trans he.symm))
  calc
    _ ≤ Cardinal.mk Label := Cardinal.mk_le_of_injective hinj
    _ = 67 := by norm_num [Label,Cardinal.mk_fintype]

theorem regions_le_of_single_bounds (A B C : Polyhedron)
    (ha : Cardinal.mk (ConnectedComponents (singleStratum A B C)) ≤ 16)
    (hb : Cardinal.mk (ConnectedComponents (singleStratum B C A)) ≤ 16)
    (hc : Cardinal.mk (ConnectedComponents (singleStratum C A B)) ≤ 16) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier)) ≤ 67 := by
  let P : Fin 3 → Polyhedron := ![A,B,C]
  have h : ConvexCover.walls P = surfaces A.carrier B.carrier C.carrier := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact mem_iUnion.mpr ⟨0,h⟩
      · exact mem_iUnion.mpr ⟨1,h⟩
      · exact mem_iUnion.mpr ⟨2,h⟩
  rw [← h]
  apply indexed_le_of_single_bounds
  intro i
  fin_cases i <;> first | exact ha | exact hb | exact hc

end
end CubeRegions.Elementary
