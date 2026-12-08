module

public import CubeRegions.Four.CertificateSound
public import CubeRegions.Four.CertificatePairs
import Mathlib.Tactic.FinCases

/-! Geometric meaning of the 183 labels. Every occupied patch meets its own
root, and different positive labels in a fixed membership mask are disjoint.
The latter assertion uses a direct circuit for each of 1,681 pairs. -/

@[expose] public section

namespace CubeRegions.Four.Certificate

/-- Zero-based mask index, followed by the local base-six patch index. -/
abbrev Tag := Σ m : Fin 15, Fin (patchCount (m.val+1))

def dataFor (m : Fin 15) : MaskData := maskTable[m.val]?.getD default

theorem dataFor_spec (m : Fin 15) : maskTable[m.val]? = some (dataFor m) := by
  have hn : maskTable.size = 15 := by decide +kernel
  have h : m.val < maskTable.size := by simpa only [hn] using m.isLt
  simp [dataFor, h]

theorem dataFor_size (m : Fin 15) : (dataFor m).patches.size = patchCount (m.val+1) := by
  have h := maskEntry_valid m (dataFor_spec m)
  simp only [maskOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem patch_bound (t : Tag) : t.2.val < (dataFor t.1).patches.size := by
  rw [dataFor_size]
  exact t.2.isLt

def node (t : Tag) : Patch := (dataFor t.1).patches[t.2.val]?.getD (.empty 0)

theorem node_spec (t : Tag) : (dataFor t.1).patches[t.2.val]? = some (node t) := by
  simp [node, patch_bound t]

noncomputable def K (t : Tag) : Set Point := cell (patchRows (t.1.val+1) t.2.val)

def label (t : Tag) : Nat := (node t).label

def slots (m : Fin 15) : Array Nat := (pairTables[m.val]?.getD default).occupied

def slot (t : Tag) : Nat := (slots t.1).toList.idxOf t.2.val

def location (i : Nat) : Nat × Nat := rootLocations[i]?.getD (0,0)

def joinMatches (p q : Nat) (e : Join) : Bool :=
  (e.left == p && e.right == q) || (e.left == q && e.right == p)

def rootLink (t : Tag) : Bool :=
  let r := location (label t - 1)
  t.1.val == r.1 && (t.2.val == r.2 || (dataFor t.1).joins.any (joinMatches t.2.val r.2))

/-- The slot is the index of this patch in the shorter occupied-patch array. -/
def tagFacts (t : Tag) : Bool :=
  match node t with
  | .empty _ => true
  | .occupied k _ =>
    decide (0 < k) && decide (k ≤ 183) && decide (slot t < (slots t.1).size) &&
      (slots t.1)[slot t]?.getD 0 == t.2.val && rootLink t

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem tag_verified (m : Fin 15) :
    ∀ p : Fin (patchCount (m.val+1)), tagFacts ⟨m, p⟩ = true := by
  fin_cases m <;> decide +kernel

private theorem occupied_facts {t : Tag} {k : Nat} {s : Sample} (he : node t = .occupied k s) :
    0 < k ∧ k ≤ 183 ∧ slot t < (slots t.1).size ∧
      (slots t.1)[slot t]?.getD 0 = t.2.val ∧ rootLink t = true := by
  have hf : tagFacts t = true := tag_verified t.1 t.2
  simpa only [tagFacts, he, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using hf

theorem label_le (t : Tag) : label t ≤ 183 := by
  cases he : node t with
  | empty c => simp [label, he, Patch.label]
  | occupied k s => simpa [label, he, Patch.label] using (occupied_facts he).2.1

theorem empty_of_label_zero (t : Tag) (h : label t = 0) : K t = ∅ := by
  cases he : node t with
  | empty c =>
    exact emptyPatch_eq_empty t.1 (dataFor_spec t.1) (patch_bound t) ((node_spec t).trans (congrArg some he))
  | occupied k s =>
    have hk : k = 0 := by simpa [label, he, Patch.label] using h
    have hp := (occupied_facts he).1
    omega

theorem nonempty_of_label_pos (t : Tag) (h : 0 < label t) : (K t).Nonempty := by
  cases he : node t with
  | empty c => simp [label, he, Patch.label] at h
  | occupied k s =>
    exact ⟨s.toPoint, occupiedPatch_mem t.1 (dataFor_spec t.1) (patch_bound t)
      ((node_spec t).trans (congrArg some he))⟩

theorem location_bounds : ∀ i : Fin 183,
    (location i.val).1 < 15 ∧ (location i.val).2 < patchCount ((location i.val).1+1) := by
  decide +kernel

def root (i : Fin 183) : Tag :=
  ⟨⟨(location i.val).1, (location_bounds i).1⟩, ⟨(location i.val).2, (location_bounds i).2⟩⟩

theorem root_label : ∀ i : Fin 183, label (root i) = i.val+1 := by decide +kernel

def labelIndex (t : Tag) (h : 0 < label t) : Fin 183 :=
  ⟨label t-1, by have := label_le t; omega⟩

theorem labelIndex_val (t : Tag) (h : 0 < label t) : (labelIndex t h).val = label t - 1 := rfl

theorem inter_root_nonempty (t : Tag) (h : 0 < label t) :
    (K t ∩ K (root (labelIndex t h))).Nonempty := by
  let r := root (labelIndex t h)
  have hl : rootLink t = true := by
    cases he : node t with
    | empty c => simp [label, he, Patch.label] at h
    | occupied k s => exact (occupied_facts he).2.2.2.2
  change (t.1.val == r.1.val && (t.2.val == r.2.val ||
    (dataFor t.1).joins.any (joinMatches t.2.val r.2.val))) = true at hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hl
  change (K t ∩ K r).Nonempty
  obtain ⟨hm, hp | ⟨e, he, hmch⟩⟩ := hl
  · have hK : K t = K r := by simp only [K, hm, hp]
    simpa only [← hK, Set.inter_self] using nonempty_of_label_pos t h
  · have hs := joinEntry_mem t.1 (dataFor_spec t.1) he
    simp only [joinMatches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmch
    rcases hmch with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact ⟨e.sample.toPoint, by simpa only [K, ← hm, hp, hq] using hs⟩
    · refine ⟨e.sample.toPoint, ?_⟩
      exact ⟨by simpa only [K, hp] using hs.2, by simpa only [K, ← hm, hq] using hs.1⟩

def slotValue (m : Fin 15) (q : Nat) : Nat := (slots m)[q]?.getD 0

def separator (m : Fin 15) (a b : Nat) : Nat :=
  let table := (pairTables[m.val]?.getD default).cuts
  (table[a]?.getD #[])[b-a-1]?.getD circuitCount

/-- A direct Farkas certificate for every distinct-label pair of occupied slots
in increasing order. Diagonal and lower-triangular entries are unused. -/
def pairOK (m : Fin 15) (a b : Nat) : Bool :=
  let p := slotValue m a
  let q := slotValue m b
  if a < b ∧ labelAt (dataFor m) p ≠ labelAt (dataFor m) q then
    blocked (patchRows (m.val+1) p ++ patchRows (m.val+1) q) (separator m a b)
  else true

private theorem pairs_verified (m : Fin 15) :
    ∀ a b : Fin (slots m).size, pairOK m a.val b.val = true := by
  fin_cases m <;> decide +kernel

private theorem slot_facts (t : Tag) (h : 0 < label t) :
    slot t < (slots t.1).size ∧ slotValue t.1 (slot t) = t.2.val := by
  cases he : node t with
  | empty c => simp [label, he, Patch.label] at h
  | occupied k s =>
    have hf := (occupied_facts he).2.2
    exact ⟨hf.1, hf.2.1⟩

private theorem ordered_disjoint (m : Fin 15) (p q : Fin (patchCount (m.val+1)))
    (hs : 0 < label ⟨m,p⟩) (ht : 0 < label ⟨m,q⟩) (hne : label ⟨m,p⟩ ≠ label ⟨m,q⟩)
    (hst : slot ⟨m,p⟩ < slot ⟨m,q⟩) : Disjoint (K ⟨m,p⟩) (K ⟨m,q⟩) := by
  let s : Tag := ⟨m,p⟩
  let t : Tag := ⟨m,q⟩
  obtain ⟨hsl, hsp⟩ := slot_facts s hs
  obtain ⟨htl, htq⟩ := slot_facts t ht
  change slotValue m (slot s) = p.val at hsp
  change slotValue m (slot t) = q.val at htq
  have hpair := pairs_verified m ⟨slot s, hsl⟩ ⟨slot t, htl⟩
  change labelAt (dataFor m) p.val ≠ labelAt (dataFor m) q.val at hne
  change slot s < slot t at hst
  have hblock : blocked (patchRows (m.val+1) p.val ++ patchRows (m.val+1) q.val)
      (separator m (slot s) (slot t)) = true := by
    simpa only [pairOK, hsp, htq, if_pos (And.intro hst hne)] using hpair
  rw [Set.disjoint_iff_inter_eq_empty]
  change cell (patchRows (m.val+1) p.val) ∩ cell (patchRows (m.val+1) q.val) = ∅
  rw [← cell_append]
  exact blocked_empty hblock

theorem disjoint_of_ne_label {s t : Tag} (hm : s.1 = t.1)
    (hs : 0 < label s) (ht : 0 < label t) (hne : label s ≠ label t) :
    Disjoint (K s) (K t) := by
  rcases s with ⟨m,p⟩
  rcases t with ⟨n,q⟩
  change m = n at hm
  subst n
  rcases lt_trichotomy (slot ⟨m,p⟩) (slot ⟨m,q⟩) with hst | heq | hts
  · exact ordered_disjoint m p q hs ht hne hst
  · have hp := (slot_facts ⟨m,p⟩ hs).2
    have hq := (slot_facts ⟨m,q⟩ ht).2
    change slotValue m (slot ⟨m,p⟩) = p.val at hp
    change slotValue m (slot ⟨m,q⟩) = q.val at hq
    have hpq : p.val = q.val := hp.symm.trans ((congrArg (slotValue m) heq).trans hq)
    apply False.elim
    apply hne
    rw [Fin.ext hpq]
  · exact (ordered_disjoint m q p ht hs (Ne.symm hne) hts).symm

end CubeRegions.Four.Certificate
