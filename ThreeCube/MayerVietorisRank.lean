module

public import ThreeCube.PairContact

/-! The linear algebra used in the two Mayer–Vietoris estimates. All maps on
the left are induced by the inclusions of the actual spaces. The topological
construction supplies the connecting map and exactness at the union. -/

@[expose] public section

namespace ThreeCube

noncomputable section

open CategoryTheory AlgebraicTopology Set

private abbrev homologyFunctor (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

abbrev rationalHomology (n : ℕ) (S : Set Point) : ModuleCat.{0} ℚ :=
  (homologyFunctor n).obj (TopCat.of S)

def inclusionHomologyMap (n : ℕ) {S U : Set Point} (h : S ⊆ U) :
    rationalHomology n S →ₗ[ℚ] rationalHomology n U :=
  ((homologyFunctor n).map (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩)).hom

/-- Addition of the two maps induced by the natural inclusions into the union. -/
def unionHomologyMap (n : ℕ) (S T : Set Point) :
    rationalHomology n S × rationalHomology n T →ₗ[ℚ] rationalHomology n (S ∪ T) :=
  (inclusionHomologyMap n (show S ⊆ S ∪ T from subset_union_left)).coprod
    (inclusionHomologyMap n (show T ⊆ S ∪ T from subset_union_right))

def componentAugmentation (ι : Type) : (ι →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ (fun _ => LinearMap.id)

/-- With finitely many components, reduced H₀ has one fewer dimension when
there is a component and is zero when there are none. -/
theorem componentAugmentation_finrank (ι : Type) [Finite ι] :
    Module.finrank ℚ (LinearMap.ker (componentAugmentation ι)) = Nat.card ι - 1 := by
  classical
  letI := Fintype.ofFinite ι
  let a := componentAugmentation ι
  change Module.finrank ℚ (LinearMap.ker a) = Nat.card ι - 1
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    letI := hempty
    have h := Submodule.finrank_le (LinearMap.ker a)
    simpa using h
  | inr hin =>
    obtain ⟨i⟩ := hin
    have hs : Function.Surjective a := by
      intro r
      exact ⟨Finsupp.single i r, by simp [a, componentAugmentation, Finsupp.lsum_single]⟩
    have h := a.finrank_range_add_finrank_ker
    simp [LinearMap.range_eq_top.mpr hs] at h
    rw [Nat.card_eq_fintype_card]
    omega

/-- The target of the connecting homomorphism in positive degree. Degree zero
is presented by coefficient vectors of total weight zero on the component set.
All spaces in the application are locally path connected finite polyhedra. -/
def reducedTarget : ℕ → Set Point → ModuleCat.{0} ℚ
  | 0, S => ModuleCat.of ℚ (LinearMap.ker (componentAugmentation (ConnectedComponents S)))
  | n+1, S => rationalHomology (n+1) S

/-- The fragment of the exact sequence used to bound the homology of a union.
The three endpoints declared finite are homology of the constituent spaces.
Finiteness of the middle space follows algebraically from exactness. -/
structure MVFragment (n : ℕ) (S T : Set Point) where
  finiteLeft : Module.Finite ℚ (rationalHomology (n+1) S)
  finiteRight : Module.Finite ℚ (rationalHomology (n+1) T)
  finiteIntersection : Module.Finite ℚ (reducedTarget n (S ∩ T))
  connecting : rationalHomology (n+1) (S ∪ T) →ₗ[ℚ] reducedTarget n (S ∩ T)
  exactAtUnion : Function.Exact (unionHomologyMap (n+1) S T) connecting

private theorem finrank_le_of_exact {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [Module.Finite ℚ A] [Module.Finite ℚ C]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (hex : Function.Exact f g) :
    Module.finrank ℚ B ≤ Module.finrank ℚ A + Module.finrank ℚ C := by
  have hex' : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
    exact LinearMap.exact_iff.mp hex
  letI : Module.Finite ℚ B := Module.Finite.of_exact hex' g.surjective_rangeRestrict
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hex] at h
  have hleft := f.finrank_range_le
  have hright := Submodule.finrank_le (LinearMap.range g)
  omega

theorem MVFragment.rank_bound {n : ℕ} {S T : Set Point} (M : MVFragment n S T) :
    betti (n+1) (S ∪ T) ≤ betti (n+1) S + betti (n+1) T +
      Module.finrank ℚ (reducedTarget n (S ∩ T)) := by
  letI := M.finiteLeft
  letI := M.finiteRight
  letI := M.finiteIntersection
  have h := finrank_le_of_exact (unionHomologyMap (n+1) S T) M.connecting M.exactAtUnion
  rw [Module.finrank_prod] at h
  exact h

theorem MVFragment.rank_two {S T : Set Point} (M : MVFragment 1 S T) :
    betti 2 (S ∪ T) ≤ betti 2 S + betti 2 T + betti 1 (S ∩ T) :=
  M.rank_bound

theorem MVFragment.rank_one {S T : Set Point} [Finite (ConnectedComponents (S ∩ T))]
    (M : MVFragment 0 S T) :
    betti 1 (S ∪ T) ≤ betti 1 S + betti 1 T + (Nat.card (ConnectedComponents (S ∩ T)) - 1) := by
  have h := M.rank_bound
  change betti 1 (S ∪ T) ≤ betti 1 S + betti 1 T +
    Module.finrank ℚ (LinearMap.ker (componentAugmentation (ConnectedComponents (S ∩ T)))) at h
  rwa [componentAugmentation_finrank] at h

end
end ThreeCube
