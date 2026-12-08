module

public import CubeRegions.Common.BoxGeometry

/-! Removing two intervals from a closed edge leaves at most one component
which reaches neither endpoint. The lemmas retain the endpoint and interval
information needed by the count. -/

@[expose] public section

namespace CubeRegions.Elementary

open Set

structure Middle (P Q : Set ℝ) (lo hi t : ℝ) : Prop where
  within : t ∈ Icc lo hi
  outside : t ∉ P ∪ Q
  left : ∃ z ∈ Icc lo t, z ∈ P ∪ Q
  right : ∃ z ∈ Icc t hi, z ∈ P ∪ Q

/-- A middle gap has an obstacle on both sides. Every choice of three
obstructed points across two middle points would repeat one obstacle. -/
theorem Middle.clear_between {P Q : Set ℝ} (hp : OrdConnected P) (hq : OrdConnected Q)
    {lo hi t u : ℝ} (ht : Middle P Q lo hi t) (hu : Middle P Q lo hi u) :
    ∀ z ∈ uIcc t u, z ∉ P ∪ Q := by
  have ordered {v w : ℝ} (hv : Middle P Q lo hi v) (hw : Middle P Q lo hi w)
      {z : ℝ} (hz : z ∈ Icc v w) : z ∉ P ∪ Q := by
    obtain ⟨l,hl,hlP | hlQ⟩ := hv.left <;>
      obtain ⟨r,hr,hrP | hrQ⟩ := hw.right <;> rintro (hzP | hzQ)
    all_goals first
      | exact hv.outside (Or.inl (hp.out' hlP hzP ⟨hl.2,hz.1⟩))
      | exact hv.outside (Or.inr (hq.out' hlQ hzQ ⟨hl.2,hz.1⟩))
      | exact hw.outside (Or.inl (hp.out' hzP hrP ⟨hz.2,hr.1⟩))
      | exact hw.outside (Or.inr (hq.out' hzQ hrQ ⟨hz.2,hr.1⟩))
      | exact hv.outside (Or.inl (hp.out' hlP hrP ⟨hl.2,hz.1.trans (hz.2.trans hr.1)⟩))
      | exact hv.outside (Or.inr (hq.out' hlQ hrQ ⟨hl.2,hz.1.trans (hz.2.trans hr.1)⟩))
  intro z hz
  rcases le_total t u with h | h
  · exact ordered ht hu (by simpa [uIcc_of_le h] using hz)
  · rw [uIcc_comm t u, uIcc_of_le h] at hz
    exact ordered hu ht hz

theorem Middle.meets_each {P Q : Set ℝ} (hp : OrdConnected P) (hq : OrdConnected Q)
    {lo hi t : ℝ} (h : Middle P Q lo hi t) :
    (∃ z ∈ Icc lo hi, z ∈ P) ∧ (∃ z ∈ Icc lo hi, z ∈ Q) := by
  obtain ⟨l,hl,hlP | hlQ⟩ := h.left <;> obtain ⟨r,hr,hrP | hrQ⟩ := h.right
  · exact (h.outside (Or.inl (hp.out' hlP hrP ⟨hl.2,hr.1⟩))).elim
  · exact ⟨⟨l,⟨hl.1,hl.2.trans h.within.2⟩,hlP⟩, ⟨r,⟨h.within.1.trans hr.1,hr.2⟩,hrQ⟩⟩
  · exact ⟨⟨r,⟨h.within.1.trans hr.1,hr.2⟩,hrP⟩, ⟨l,⟨hl.1,hl.2.trans h.within.2⟩,hlQ⟩⟩
  · exact (h.outside (Or.inr (hq.out' hlQ hrQ ⟨hl.2,hr.1⟩))).elim

theorem Middle.no_common_endpoint {P Q : Set ℝ} (hp : OrdConnected P) (hq : OrdConnected Q)
    {lo hi t : ℝ} (h : Middle P Q lo hi t) :
    lo ∉ P ∩ Q ∧ hi ∉ P ∩ Q := by
  constructor
  · rintro ⟨hP,hQ⟩
    obtain ⟨z,hz,hzP | hzQ⟩ := h.right
    · exact h.outside (Or.inl (hp.out' hP hzP ⟨h.within.1,hz.1⟩))
    · exact h.outside (Or.inr (hq.out' hQ hzQ ⟨h.within.1,hz.1⟩))
  · rintro ⟨hP,hQ⟩
    obtain ⟨z,hz,hzP | hzQ⟩ := h.left
    · exact h.outside (Or.inl (hp.out' hzP hP ⟨hz.2,h.within.2⟩))
    · exact h.outside (Or.inr (hq.out' hzQ hQ ⟨hz.2,h.within.2⟩))

end CubeRegions.Elementary
