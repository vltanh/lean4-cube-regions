module

public import CubeRegions.Three.Escher.Sharpness

/-! Reconstruction of an Escher witness from its axis, diagonal and
coordinate-sign masks. All computations are finite integer comparisons. -/

@[expose] public section

namespace CubeRegions.Escher

abbrev Mask := Bool × Bool × Bool

def readMask (m : Mask) (i : Fin 3) : Bool := ![m.1, m.2.1, m.2.2] i

/-- Some cube contains the point. At most one axis threshold is exceeded,
and its corresponding diagonal threshold is then at most its limit. -/
def legalMasks (a d : Mask) : Prop :=
  (∃ i, readMask a i = false ∧ readMask d i = false) ∧
  (∀ i j, readMask a i = true → readMask a j = true → i = j) ∧
  (∀ i, readMask a i = true → readMask d i = false)

private instance (a d : Mask) : Decidable (legalMasks a d) := by
  unfold legalMasks
  infer_instance

def aboveMask (a d n : Mask) (i : Fin 3) : Face → Bool
  | .inl s => readMask a i && (s == readMask n i)
  | .inr (s, t) =>
    readMask d i && (s == readMask n (i+1)) && (t == readMask n (i+2))

private def ofMasks (a d n : Mask) : Witness :=
  (decode (aboveMask a d n)).getD .center

/-- Partition the computation by the 64 pairs of unsigned masks. The decoder
constructs the row directly, so each admissible case needs only the eight
coordinate-sign choices and eighteen supporting forms. -/
private theorem mask_certificate (a d : Mask) :
    legalMasks a d → ∀ (n : Mask) (i : Fin 3) (f : Face),
      code (ofMasks a d n) i f = aboveMask a d n i f := by
  rcases a with ⟨a₀, a₁, a₂⟩
  rcases d with ⟨d₀, d₁, d₂⟩
  cases a₀ <;> cases a₁ <;> cases a₂ <;>
    cases d₀ <;> cases d₁ <;> cases d₂ <;> decide +kernel

theorem witness_for_masks (a d n : Mask) (hl : legalMasks a d) :
    ∃ w : Witness, ∀ i f, code w i f = aboveMask a d n i f :=
  ⟨ofMasks a d n, mask_certificate a d hl n⟩

end CubeRegions.Escher
