module

public import ThreeCube.Regions

/-!
# The Escher lower bound

The integer entries below denote tenths. Each witness lies in the interior of a
cube. Inside that cube, every supporting plane of any of the three cubes agrees
with the corresponding face wherever the plane meets the open cube. Consequently
a connected component containing the witness preserves all eighteen strict
face signs. Finite arithmetic distinguishes the sixty-seven witnesses.

This file is an uncompiled draft.
-/

@[expose] public section

namespace ThreeCube.Escher

open Set

noncomputable def body (i : Fin 3) : Set Point :=
  {x | |x i| ≤ 1 ∧ |x (i + 1)| + |x (i + 2)| ≤ Real.sqrt 2}

noncomputable def openBody (i : Fin 3) : Set Point :=
  {x | |x i| < 1 ∧ |x (i + 1)| + |x (i + 2)| < Real.sqrt 2}

private theorem sqrt_bounds : 14 / 10 < Real.sqrt 2 ∧ Real.sqrt 2 < 15 / 10 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  constructor
  · apply (sq_lt_sq₀ (by norm_num) hp).mp
    rw [h]
    norm_num
  · apply (sq_lt_sq₀ hp (by norm_num)).mp
    rw [h]
    norm_num

theorem body_closed (i : Fin 3) : IsClosed (body i) :=
  (isClosed_le (continuous_apply i).abs continuous_const).inter
    (isClosed_le ((continuous_apply (i + 1)).abs.add
      (continuous_apply (i + 2)).abs) continuous_const)

theorem openBody_open (i : Fin 3) : IsOpen (openBody i) :=
  (isOpen_lt (continuous_apply i).abs continuous_const).inter
    (isOpen_lt ((continuous_apply (i + 1)).abs.add
      (continuous_apply (i + 2)).abs) continuous_const)

private theorem interior_body (i : Fin 3) : interior (body i) = openBody i := by
  have hsub : openBody i ⊆ body i := fun _ h => ⟨h.1.le, h.2.le⟩
  refine Subset.antisymm ?_ (interior_maximal hsub (openBody_open i))
  intro x hx
  have hopen : IsOpen ((fun t : ℝ => t • x) ⁻¹' interior (body i)) :=
    isOpen_interior.preimage (continuous_id.smul continuous_const)
  have hone : (1 : ℝ) ∈ (fun t : ℝ => t • x) ⁻¹' interior (body i) := by simpa using hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 1 hone
  let t := 1 + r / 2
  have ht : 1 < t := by dsimp [t]; linarith
  have hnear : t ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
    dsimp [t]
    linarith
  have hbody : t • x ∈ body i := interior_subset (hball hnear)
  change |t * x i| ≤ 1 ∧ |t * x (i + 1)| + |t * x (i + 2)| ≤ Real.sqrt 2 at hbody
  simp only [abs_mul, abs_of_pos (show 0 < t by linarith), ← mul_add] at hbody
  have shrink {a b : ℝ} (hb : 0 < b) (hab : t * a ≤ b) : a < b := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr ht) (lt_of_lt_of_le hb h)]
  exact ⟨shrink zero_lt_one hbody.1, shrink (Real.sqrt_pos.2 (by norm_num)) hbody.2⟩

theorem frontier_body (i : Fin 3) : frontier (body i) = body i \ openBody i := by
  rw [frontier, (body_closed i).closure_eq, interior_body]

theorem openBody_coord_lt {i : Fin 3} {x : Point} (hx : x ∈ openBody i) (j : Fin 3) :
    |x j| < Real.sqrt 2 := by
  rcases hx with ⟨ha, hb⟩
  have hs := sqrt_bounds.1
  fin_cases i <;> fin_cases j <;> norm_num at ha hb ⊢ <;>
    linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]

theorem openBody_bounded (i : Fin 3) : Bornology.IsBounded (openBody i) := by
  apply (isCompact_Icc (a := fun _ : Fin 3 => (-2 : ℝ)) (b := fun _ : Fin 3 => (2 : ℝ))).isBounded.subset
  intro x hx
  have h (j : Fin 3) : |x j| ≤ 2 := by
    have := openBody_coord_lt hx j
    linarith [sqrt_bounds.2]
  exact ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩

/-- A choice of one of the six outward supporting forms of a cube. -/
abbrev Face := Bool ⊕ (Bool × Bool)

def signed {R : Type*} [Neg R] (s : Bool) (z : R) : R := if s then -z else z

def faceValue {R : Type*} [AddGroup R] (x : Fin 3 → R) (i : Fin 3) : Face → R
  | .inl s => signed s (x i)
  | .inr (s, t) => signed s (x (i + 1)) + signed t (x (i + 2))

noncomputable def level : Face → ℝ
  | .inl _ => 1
  | .inr _ => Real.sqrt 2

private theorem abs_signed (s : Bool) (a : ℝ) : |signed s a| = |a| := by
  cases s <;> simp [signed]

theorem continuous_faceValue (i : Fin 3) (f : Face) :
    Continuous (fun x : Point => faceValue x i f) := by
  rcases f with s | ⟨s, t⟩
  · cases s <;> simp [faceValue, signed] <;> fun_prop
  · cases s <;> cases t <;> simp [faceValue, signed] <;> fun_prop

/-- Inside any open cube, equality in any supporting plane hits a genuine face. -/
theorem supporting_plane_hits {x : Point} {a i : Fin 3} (ha : x ∈ openBody a)
    (f : Face) (he : faceValue x i f = level f) : x ∈ frontier (body i) := by
  have hab : |x i| = 1 ∨ |x (i + 1)| + |x (i + 2)| = Real.sqrt 2 := by
    rcases f with s | ⟨s, t⟩
    · left
      simpa [abs_signed, faceValue, level] using congrArg abs he
    · right
      let u := signed s (x (i + 1))
      let v := signed t (x (i + 2))
      change u + v = Real.sqrt 2 at he
      have hu : |u| = |x (i + 1)| := abs_signed _ _
      have hv : |v| = |x (i + 2)| := abs_signed _ _
      have hupos : 0 < u := by
        linarith [le_abs_self v, openBody_coord_lt ha (i + 2)]
      have hvpos : 0 < v := by
        linarith [le_abs_self u, openBody_coord_lt ha (i + 1)]
      rwa [← hu, ← hv, abs_of_pos hupos, abs_of_pos hvpos]
  rw [frontier_body]
  rcases ha with ⟨ha₁, ha₂⟩
  change (_ ∧ _) ∧ ¬ (_ ∧ _)
  rcases hab with hab | hab <;> fin_cases a <;> fin_cases i <;>
    norm_num [body, openBody] at * <;>
    constructor <;> first | (constructor <;> linarith) | (rintro ⟨h₁, h₂⟩; linarith)

/-- The index set records coordinate rotations and independent sign changes. -/
inductive Witness
  | center
  | doubleAxis (i : Fin 3) (s : Bool)
  | doubleSlant (i : Fin 3) (t u : Bool)
  | singleY (i : Fin 3) (s t : Bool)
  | singleZ (i : Fin 3) (s u : Bool)
  | singleMixed (i : Fin 3) (s t u : Bool)
  deriving DecidableEq, Fintype

def rotated (i : Fin 3) (a b c : ℤ) (j : Fin 3) : ℤ :=
  if j = i then a else if j = i + 1 then b else c

def sample : Witness → Fin 3 → ℤ
  | .center => fun _ => 0
  | .doubleAxis i s => rotated i (signed s 11) 0 0
  | .doubleSlant i t u => rotated i 0 (signed t 8) (signed u 8)
  | .singleY i s t => rotated i (signed s 6) (signed t 11) 0
  | .singleZ i s u => rotated i (signed s 6) 0 (signed u 11)
  | .singleMixed i s t u => rotated i (signed s 9) (signed t 6) (signed u 6)

noncomputable def point (w : Witness) (j : Fin 3) : ℝ := (sample w j : ℝ) / 10

private def intInside (w : Witness) (i : Fin 3) : Prop :=
  |sample w i| < 10 ∧ |sample w (i + 1)| + |sample w (i + 2)| ≤ 14

private def intOutside (w : Witness) (i : Fin 3) : Prop :=
  10 < |sample w i| ∨ 15 ≤ |sample w (i + 1)| + |sample w (i + 2)|

private instance (w : Witness) (i : Fin 3) : Decidable (intInside w i) := by
  unfold intInside
  infer_instance

private instance (w : Witness) (i : Fin 3) : Decidable (intOutside w i) := by
  unfold intOutside
  infer_instance

def intLevel : Face → ℤ
  | .inl _ => 10
  | .inr _ => 14

def code (w : Witness) (i : Fin 3) (f : Face) : Bool :=
  decide (intLevel f < faceValue (sample w) i f)

/-- Extract the first violated face in a cube. All the samples have at most one
violation in each cube. The order makes the decoder total on arbitrary codes. -/
def violated (c : Face → Bool) : Option Face :=
  let faces : List Face :=
    [.inl false, .inl true, .inr (false, false), .inr (false, true),
      .inr (true, false), .inr (true, true)]
  faces.find? c

private def decodeDouble (i : Fin 3) : Face → Witness
  | .inl s => .doubleAxis i s
  | .inr (t, u) => .doubleSlant i t u

/-- When only cube i contains the sample, the other two cubes record signs in
cyclic coordinate order (z,x) and (x,y) relative to i. -/
private def decodeSingle (i : Fin 3) : Face → Face → Option Witness
  | .inl t, .inr (s, _) => some (.singleY i s t)
  | .inr (_, s), .inl u => some (.singleZ i s u)
  | .inr (u, _), .inr (s, t) => some (.singleMixed i s t u)
  | .inl _, .inl _ => none

def decode (c : Fin 3 → Face → Bool) : Option Witness :=
  match violated (c 0), violated (c 1), violated (c 2) with
  | none, none, none => some .center
  | some f, none, none => some (decodeDouble 0 f)
  | none, some f, none => some (decodeDouble 1 f)
  | none, none, some f => some (decodeDouble 2 f)
  | none, some f, some g => decodeSingle 0 f g
  | some g, none, some f => decodeSingle 1 f g
  | some f, some g, none => decodeSingle 2 f g
  | some _, some _, some _ => none

theorem witness_count : Fintype.card Witness = 67 := by decide +kernel

/-- Each of the 67 rows checks containment, avoidance of the three boundaries,
and a left inverse for the face-sign map. Each branch reduces exact integer
inequalities with the Lean kernel. -/
private theorem sample_certificate (w : Witness) :
    (∃ i, intInside w i) ∧ (∀ i, intInside w i ∨ intOutside w i) ∧
      decode (code w) = some w := by
  cases w with
  | center => decide +kernel
  | doubleAxis i s => fin_cases i <;> cases s <;> decide +kernel
  | doubleSlant i t u => fin_cases i <;> cases t <;> cases u <;> decide +kernel
  | singleY i s t => fin_cases i <;> cases s <;> cases t <;> decide +kernel
  | singleZ i s u => fin_cases i <;> cases s <;> cases u <;> decide +kernel
  | singleMixed i s t u => fin_cases i <;> cases s <;> cases t <;> cases u <;> decide +kernel

private theorem codes_distinguish (w v : Witness) (h : ∀ i f, code w i f = code v i f) : w = v := by
  have heq : code w = code v := funext fun i => funext (h i)
  have hinv := congrArg decode heq
  rw [(sample_certificate w).2.2, (sample_certificate v).2.2] at hinv
  exact Option.some.inj hinv

private theorem point_abs (w : Witness) (i : Fin 3) :
    |point w i| = ((|sample w i| : ℤ) : ℝ) / 10 := by
  simp [point, abs_div]

private theorem intInside_sound {w i} (h : intInside w i) : point w ∈ openBody i := by
  obtain ⟨ha, hb⟩ := h
  have ha' : ((|sample w i| : ℤ) : ℝ) < 10 := by exact_mod_cast ha
  have hb' : ((|sample w (i + 1)| : ℤ) : ℝ) + ((|sample w (i + 2)| : ℤ) : ℝ) ≤ 14 := by
    exact_mod_cast hb
  change |point w i| < 1 ∧ |point w (i + 1)| + |point w (i + 2)| < Real.sqrt 2
  simp only [point_abs]
  constructor <;> linarith [sqrt_bounds.1]

theorem point_in_open (w : Witness) : ∃ i, point w ∈ openBody i := by
  obtain ⟨i, hi⟩ := (sample_certificate w).1
  exact ⟨i, intInside_sound hi⟩

private theorem intOutside_sound {w i} (h : intOutside w i) : point w ∉ body i := by
  rintro ⟨ha, hb⟩
  simp only [point_abs] at ha hb
  rcases h with h | h
  · have h' : (10 : ℝ) < ((|sample w i| : ℤ) : ℝ) := by exact_mod_cast h
    linarith
  · have h' : (15 : ℝ) ≤ ((|sample w (i + 1)| : ℤ) : ℝ) + ((|sample w (i + 2)| : ℤ) : ℝ) := by
      exact_mod_cast h
    linarith [sqrt_bounds.2]

theorem faceValue_point (w : Witness) (i : Fin 3) (f : Face) :
    faceValue (point w) i f = (faceValue (sample w) i f : ℝ) / 10 := by
  rcases f with s | ⟨s, t⟩
  · cases s <;> simp [faceValue, signed, point, neg_div]
  · cases s <;> cases t <;> simp [faceValue, signed, point, add_div, neg_div]

theorem code_true (w : Witness) (i : Fin 3) (f : Face) :
    code w i f = true ↔ level f < faceValue (point w) i f := by
  rw [faceValue_point]
  simp only [code, decide_eq_true_eq]
  generalize faceValue (sample w) i f = k
  rcases f with s | st
  · change 10 < k ↔ 1 < (k : ℝ) / 10
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    simp only [one_mul]
    constructor <;> intro h <;> exact_mod_cast h
  · change 14 < k ↔ Real.sqrt 2 < (k : ℝ) / 10
    constructor
    · intro h
      have hi : 15 ≤ k := by omega
      have hr : (15 : ℝ) ≤ k := by exact_mod_cast hi
      linarith [sqrt_bounds.2]
    · intro h
      by_contra! hk
      have hr : (k : ℝ) ≤ 14 := by exact_mod_cast hk
      linarith [sqrt_bounds.1]

noncomputable abbrev walls := surfaces (body 0) (body 1) (body 2)

theorem wall_subset (i : Fin 3) : frontier (body i) ⊆ walls := by
  fin_cases i <;> intro x hx <;> simp [walls, surfaces, hx]

theorem point_free (w : Witness) : point w ∈ wallsᶜ := by
  have h (i : Fin 3) : point w ∉ frontier (body i) := by
    rw [frontier_body]
    rcases (sample_certificate w).2.1 i with hin | hout
    · exact fun hfront => hfront.2 (intInside_sound hin)
    · exact fun hfront => intOutside_sound hout hfront.1
  simp [walls, surfaces, h]

noncomputable def component (w : Witness) := connectedComponentIn wallsᶜ (point w)

private theorem component_in_cube {w i} (h : intInside w i) : component w ⊆ openBody i := by
  refine IsPreconnected.subset_left_of_subset_union (openBody_open i)
    (body_closed i).isOpen_compl ?_ ?_ ?_ isPreconnected_connectedComponentIn
  · exact Set.disjoint_left.mpr fun _ hin hout => hout ⟨hin.1.le, hin.2.le⟩
  · intro x hx
    by_cases hin : x ∈ openBody i
    · exact Or.inl hin
    · apply Or.inr
      intro hclosed
      have hfront : x ∈ frontier (body i) := by rw [frontier_body]; exact ⟨hclosed, hin⟩
      exact (connectedComponentIn_subset _ _ hx) (wall_subset i hfront)
  · exact ⟨point w, mem_connectedComponentIn (point_free w), intInside_sound h⟩

noncomputable def region (w : Witness) : BoundedRegion walls :=
  ⟨component w, ⟨⟨point w, point_free w, rfl⟩, by
    obtain ⟨i, hi⟩ := (sample_certificate w).1
    exact (openBody_bounded i).subset (component_in_cube hi)⟩⟩

private theorem signs_preserved {w : Witness} {x : Point} (hx : x ∈ component w) (i : Fin 3)
    (f : Face) (hw : code w i f = true) : level f < faceValue x i f := by
  obtain ⟨a, ha⟩ := (sample_certificate w).1
  refine IsPreconnected.lt_of_ne isPreconnected_connectedComponentIn
    (continuous_faceValue i f).continuousOn ?_ ?_ hx
  · intro y hy he
    have hf := supporting_plane_hits (component_in_cube ha hy) f he
    exact (connectedComponentIn_subset _ _ hy) (wall_subset i hf)
  · exact ⟨point w, mem_connectedComponentIn (point_free w), (code_true _ _ _).mp hw⟩

theorem region_injective : Function.Injective region := by
  intro w v he
  have hc : component w = component v := congrArg Subtype.val he
  have hv : point v ∈ component w := by rw [hc]; exact mem_connectedComponentIn (point_free v)
  have hw : point w ∈ component v := by rw [← hc]; exact mem_connectedComponentIn (point_free w)
  apply codes_distinguish w v
  intro i f
  have h₁ : code w i f = true → code v i f = true :=
    fun h => (code_true _ _ _).mpr (signs_preserved hv i f h)
  have h₂ : code v i f = true → code w i f = true :=
    fun h => (code_true _ _ _).mpr (signs_preserved hw i f h)
  cases hh : code w i f <;> cases hh' : code v i f <;> simp_all

/-- Sixty-seven distinct bounded components of the three cube surfaces' complement. -/
theorem lower_bound :
    67 ≤ Cardinal.mk (BoundedRegion (surfaces (body 0) (body 1) (body 2))) := by
  calc
    (67 : Cardinal) = Cardinal.mk Witness := by simp [Cardinal.mk_fintype, witness_count]
    _ ≤ Cardinal.mk (BoundedRegion walls) := Cardinal.mk_le_of_injective region_injective

end ThreeCube.Escher
