module

public import CubeRegions.Common.BoxGeometry

/-! A finite forest connecting corners of a box outside a six-halfspace
obstacle. A corner chooses its first violated halfspace and flips an
incorrect coordinate toward the corner maximizing that defining linear
form. A step either decreases the halfspace index, or keeps that index
and decreases the Hamming distance to its maximizing corner. -/

@[expose] public section

namespace CubeRegions.Elementary

open Set

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def obstacleVertices (r : ℝ) (p : Fin 6 → Halfspace) : Finset Corner := by
  classical
  exact Finset.univ.filter (fun v => ∃ i, (p i).offset < (p i).normal (cornerPoint r v))

theorem mem_obstacleVertices {r : ℝ} {p : Fin 6 → Halfspace} {v : Corner} :
    v ∈ obstacleVertices r p ↔ ∃ i, (p i).offset < (p i).normal (cornerPoint r v) := by
  classical
  simp [obstacleVertices]

structure ObstacleForest (r : ℝ) (p : Fin 6 → Halfspace) where
  edges : Finset Edge
  child : Edge → Corner
  parent : Edge → Corner
  height : Corner → ℕ
  child_injective : Set.InjOn child (edges : Set Edge)
  ends : ∀ e ∈ edges, ∃ b : Bool, child e = endCorner e b ∧ parent e = endCorner e (!b)
  decreases : ∀ e ∈ edges, height (parent e) < height (child e)
  guard : ∀ e ∈ edges, ∃ i : Fin 6, ∀ b : Bool,
    (p i).offset < (p i).normal (cornerPoint r (endCorner e b))
  child_mem : ∀ e ∈ edges, child e ∈ obstacleVertices r p
  parent_mem : ∀ e ∈ edges, parent e ∈ obstacleVertices r p
  card_bound : (obstacleVertices r p).card ≤ edges.card + 6

private def edgeAt (v : Corner) (j : Fin 3) : Edge := (j, v (j+1), v (j+2))

private def flip (v : Corner) (j : Fin 3) : Corner :=
  fun k => if k = j then !(v k) else v k

private def axis (v w : Corner) : Fin 3 :=
  if v 0 ≠ w 0 then 0 else if v 1 ≠ w 1 then 1 else 2

private def differences (v w : Corner) : ℕ := (Finset.univ.filter (fun j => v j ≠ w j)).card

-- These finite calculations use kernel reduction on the eight signs of a cube.
private theorem axis_changes : ∀ v w : Corner, v ≠ w → v (axis v w) ≠ w (axis v w) := by decide +kernel
private theorem differences_bound : ∀ v w : Corner, differences v w ≤ 3 := by decide +kernel
private theorem flip_improves : ∀ v w : Corner, v ≠ w →
    differences (flip v (axis v w)) w < differences v w := by decide +kernel
private theorem edge_endpoints : ∀ v j,
    endCorner (edgeAt v j) (v j) = v ∧
    endCorner (edgeAt v j) (!(v j)) = flip v j := by decide +kernel
private theorem same_edge : ∀ v w i j,
    edgeAt v i = edgeAt w j → v ≠ w → flip v i = w ∧ flip w j = v := by decide +kernel

private def unit (j : Fin 3) : Point := fun k => if k = j then 1 else 0

private def peak (h : Halfspace) : Corner := by
  classical
  exact fun j => decide (0 ≤ h.normal (unit j))

/-- A coordinate flip toward the maximizer can never decrease the linear form. -/
private theorem flip_toward_peak (r : ℝ) (hr : 0 ≤ r) (h : Halfspace)
    (v : Corner) (j : Fin 3) (hd : v j ≠ peak h j) :
    h.normal (cornerPoint r v) ≤ h.normal (cornerPoint r (flip v j)) := by
  let d := (if !(v j) then r else -r) - (if v j then r else -r)
  have he : cornerPoint r (flip v j) - cornerPoint r v = d • unit j := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [cornerPoint, flip, d, unit, smul_eq_mul]
    · simp [cornerPoint, flip, d, unit, hk, smul_eq_mul]
  have hgain : 0 ≤ d * h.normal (unit j) := by
    by_cases hp : 0 ≤ h.normal (unit j)
    · have hb : v j = false := by
        cases hv : v j <;> simp [peak, hp, hv] at hd ⊢
      apply mul_nonneg _ hp
      simp [d, hb]
      linarith
    · have hb : v j = true := by
        cases hv : v j <;> simp [peak, hp, hv] at hd ⊢
      apply mul_nonneg_of_nonpos_of_nonpos _ (le_of_not_ge hp)
      simp [d, hb]
      linarith
  have val := congrArg h.normal he
  rw [map_sub, map_smul] at val
  change _ - _ = d * h.normal (unit j) at val
  linarith

/-- The forest edges and their certificates are constructed in Lean from the
six affine inequalities; all geometry is in the box's local coordinates. -/
@[no_expose] def obstacle_forest (r : ℝ) (hr : 0 ≤ r) (p : Fin 6 → Halfspace) : ObstacleForest r p := by
  classical
  let V := obstacleVertices r p
  let bad (v : Corner) : Finset (Fin 6) :=
    Finset.univ.filter (fun i => (p i).offset < (p i).normal (cornerPoint r v))
  let face (v : Corner) : Fin 6 := if h : (bad v).Nonempty then (bad v).min' h else 0
  have hv_iff (v : Corner) : v ∈ V ↔ (bad v).Nonempty := by
    simp [V, mem_obstacleVertices, bad, Finset.Nonempty]
  have selected (v : Corner) (hv : v ∈ V) : face v ∈ bad v := by
    simpa [face, (hv_iff v).mp hv] using (bad v).min'_mem ((hv_iff v).mp hv)
  let target (v : Corner) := peak (p (face v))
  let ax (v : Corner) := axis v (target v)
  let next (v : Corner) := flip v (ax v)
  let edge (v : Corner) := edgeAt v (ax v)
  let height (v : Corner) := (face v).val * 4 + differences v (target v)
  let N := V.filter (fun v => v ≠ target v)
  let R := V.filter (fun v => v = target v)
  let E := N.image edge
  have still_bad {v : Corner} (hv : v ∈ N) : face v ∈ bad (next v) := by
    obtain ⟨hvV, hvN⟩ := Finset.mem_filter.mp hv
    have hs := (Finset.mem_filter.mp (selected v hvV)).2
    have hgain := flip_toward_peak r hr (p (face v)) v (ax v) (axis_changes v (target v) hvN)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.trans_le hgain⟩
  have next_mem {v : Corner} (hv : v ∈ N) : next v ∈ V :=
    (hv_iff _).mpr ⟨face v, still_bad hv⟩
  have drop {v : Corner} (hv : v ∈ N) : height (next v) < height v := by
    have hmin : face (next v) ≤ face v := by
      simp only [face, dite_eq_left ((hv_iff _).mp (next_mem hv))]
      exact (bad (next v)).min'_le _ (still_bad hv)
    rcases lt_or_eq_of_le hmin with lt | eq
    · have hidx : (face (next v)).val < (face v).val := lt
      have hd := differences_bound (next v) (target (next v))
      dsimp only [height]
      omega
    · have ht : target (next v) = target v := congrArg (fun i => peak (p i)) eq
      have hd := flip_improves v (target v) (Finset.mem_filter.mp hv).2
      dsimp only [height]
      rw [eq, ht]
      exact Nat.add_lt_add_left hd _
  have injEdge : Set.InjOn edge (N : Set Corner) := by
    intro v hv w hw he
    by_contra ne
    obtain ⟨h₁, h₂⟩ := same_edge v w (ax v) (ax w) he ne
    have h₁' : next v = w := h₁
    have h₂' : next w = v := h₂
    have a := drop hv
    have b := drop hw
    rw [h₁'] at a
    rw [h₂'] at b
    omega
  let child (e : Edge) : Corner := if h : e ∈ E then (Finset.mem_image.mp h).choose else endCorner e false
  have child_spec {e : Edge} (he : e ∈ E) : child e ∈ N ∧ edge (child e) = e := by
    simpa only [child, dite_eq_left he] using (Finset.mem_image.mp he).choose_spec
  have roots_le : R.card ≤ 6 := by
    have inj : Set.InjOn face (R : Set Corner) := by
      intro v hv w hw he
      have ht : target v = target w := congrArg (fun i => peak (p i)) he
      exact (Finset.mem_filter.mp hv).2.trans (ht.trans (Finset.mem_filter.mp hw).2.symm)
    calc
      R.card = (R.image face).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 6 := by decide +kernel
  refine ⟨E, child, (fun e => next (child e)), height, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he f hf h
    exact (child_spec he).2.symm.trans ((congrArg edge h).trans (child_spec hf).2)
  · intro e he
    let v := child e
    have h := edge_endpoints v (ax v)
    refine ⟨v (ax v), ?_, ?_⟩
    · calc
        child e = endCorner (edge v) (v (ax v)) := h.1.symm
        _ = endCorner e (v (ax v)) := congrArg (fun z => endCorner z (v (ax v))) (child_spec he).2
    · calc
        next (child e) = endCorner (edge v) (!(v (ax v))) := h.2.symm
        _ = endCorner e (!(v (ax v))) := congrArg (fun z => endCorner z (!(v (ax v)))) (child_spec he).2
  · intro e he
    exact drop (child_spec he).1
  · intro e he
    let v := child e
    have hv : v ∈ N := (child_spec he).1
    have hs := (Finset.mem_filter.mp (selected v (Finset.mem_filter.mp hv).1)).2
    have hn := (Finset.mem_filter.mp (still_bad hv)).2
    have h := edge_endpoints v (ax v)
    refine ⟨face v, ?_⟩
    intro b
    have he' : e = edgeAt v (ax v) := (child_spec he).2.symm
    rw [he']
    by_cases hb : b = v (ax v)
    · rw [hb, h.1]
      exact hs
    · have hb' : b = !(v (ax v)) := by cases b <;> cases ht : v (ax v) <;> simp_all
      rw [hb', h.2]
      exact hn
  · intro e he
    exact (Finset.mem_filter.mp (child_spec he).1).1
  · intro e he
    exact next_mem (child_spec he).1
  · have hsplit : R.card + N.card = V.card :=
      Finset.card_filter_add_card_filter_not (s := V) (fun v => v = target v)
    have hcard : E.card = N.card := Finset.card_image_of_injOn injEdge
    change V.card ≤ E.card + 6
    omega


/-- Every point of a forest edge violates its guarding halfspace. -/
theorem ObstacleForest.edge_free {r : ℝ} {p : Fin 6 → Halfspace} (F : ObstacleForest r p)
    (e : Edge) (he : e ∈ F.edges) {t : ℝ} (ht : t ∈ Set.Icc (-r) r) :
    edgePoint r e t ∉ solid p := by
  obtain ⟨i, hi⟩ := F.guard e he
  let H : Set Point := {x | (p i).offset < (p i).normal x}
  have hc : Convex ℝ H := convex_halfSpace_gt (p i).normal.toLinearMap.isLinear (p i).offset
  have hec : Convex ℝ ((edgePoint r e) ⁻¹' H) := by
    intro x hx y hy a b ha hb hab
    change edgePoint r e (a*x+b*y) ∈ H
    rw [edge_affine _ _ _ _ _ _ hab]
    exact hc hx hy ha hb hab
  have hl : -r ∈ (edgePoint r e) ⁻¹' H := by
    change (p i).offset < (p i).normal (edgePoint r e (-r))
    simpa only [end_false] using hi false
  have hu : r ∈ (edgePoint r e) ⁻¹' H := by
    change (p i).offset < (p i).normal (edgePoint r e r)
    simpa only [end_true] using hi true
  exact outside_iff.mpr ⟨i, hec.ordConnected.out hl hu ht⟩

theorem ObstacleForest.endpoint_mem {r : ℝ} {p : Fin 6 → Halfspace} (F : ObstacleForest r p)
    (e : Edge) (he : e ∈ F.edges) (b : Bool) : endCorner e b ∈ obstacleVertices r p := by
  obtain ⟨i, hi⟩ := F.guard e he
  exact mem_obstacleVertices.mpr ⟨i, hi b⟩

end
end CubeRegions.Elementary
