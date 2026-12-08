module

public import CubeRegions.Defs
public import Mathlib.Algebra.Module.Submodule.Union

/-! A linear height separating the vertices of a finite configuration. -/

@[expose] public section

namespace CubeRegions

/-- Choose one dual vector avoiding the annihilator of every nonzero difference. -/
theorem exists_separating_height (V : Finset Point) :
    ∃ L : Module.Dual ℝ Point, Set.InjOn L (V : Set Point) := by
  classical
  let P := {p : ↥V × ↥V // p.1 ≠ p.2}
  let diff (p : P) : Point := p.val.1.val - p.val.2.val
  have hn (p : P) : diff p ≠ 0 :=
    sub_ne_zero.mpr (fun h => p.property (Subtype.ext h))
  obtain ⟨L,hL⟩ : ∃ L : Module.Dual ℝ Point, ∀ p : P, L (diff p) ≠ 0 :=
    Module.exists_dual_forall_apply_ne_zero diff hn
  refine ⟨L, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  let p : P := ⟨(⟨x,hx⟩, ⟨y,hy⟩), fun he => hne (congrArg Subtype.val he)⟩
  apply hL p
  change L (x - y) = 0
  rw [map_sub, hxy, sub_self]

theorem exists_separating_height_of_finite {X : Set Point} (hX : X.Finite) :
    ∃ L : Module.Dual ℝ Point, Set.InjOn L X := by
  classical
  simpa only [Set.Finite.coe_toFinset] using exists_separating_height hX.toFinset

end CubeRegions
