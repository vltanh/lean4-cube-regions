module

public import CubeRegions.Common.CubePolyhedron
public import CubeRegions.Three.Polytope.RegionBound

/-! Four boundaries, using the same topological inputs as the three-polyhedron bound. -/

@[expose] public section

namespace CubeRegions.Four

noncomputable section

/-- The four cube or polyhedron boundaries whose complement is being counted. -/
def surfaces (A B C D : Set Point) : Set Point :=
  frontier A ∪ frontier B ∪ frontier C ∪ frontier D

/-- First Betti number over the rationals of the common boundary of two polyhedra. -/
def pairRank (A B : Polyhedron) : ℕ :=
  betti 1 (frontier A.carrier ∩ frontier B.carrier)

/-- Sum over the six unordered pairs. -/
def pairRankSum (A B C D : Polyhedron) : ℕ :=
  pairRank A B + pairRank A C + pairRank B C +
    pairRank A D + pairRank B D + pairRank C D

private theorem component_card_union_le (S T : Set Point) :
    Cardinal.mk (ConnectedComponents ↥(S ∪ T)) ≤
      Cardinal.mk (ConnectedComponents S) + Cardinal.mk (ConnectedComponents T) := by
  let left := (continuous_inclusion (show S ⊆ S ∪ T from Set.subset_union_left)).connectedComponentsMap
  let right := (continuous_inclusion (show T ⊆ S ∪ T from Set.subset_union_right)).connectedComponentsMap
  have surj : Function.Surjective (Sum.elim left right) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases x.property with hx | hx
    · exact ⟨Sum.inl (ConnectedComponents.mk (⟨x.val, hx⟩ : S)), rfl⟩
    · exact ⟨Sum.inr (ConnectedComponents.mk (⟨x.val, hx⟩ : T)), rfl⟩
  simpa only [Cardinal.mk_sum, Cardinal.lift_id] using Cardinal.mk_le_of_surjective surj

private theorem component_nat_le {S : Set Point} {n : ℕ}
    (h : Cardinal.mk (ConnectedComponents S) ≤ (n : Cardinal)) :
    Nat.card (ConnectedComponents S) ≤ n := by
  have h' := Cardinal.toNat_le_toNat h Cardinal.natCast_lt_aleph0
  rwa [Cardinal.toNat_natCast] at h'

/-- Adding the second trace to a boundary uses at most 32 triple components. -/
private theorem two_traces (top : PolyhedralTopology) (A B C : Polyhedron) :
    betti 1 ((frontier A.carrier ∪ frontier B.carrier) ∩ frontier C.carrier) ≤
      pairRank A C + pairRank B C + 31 := by
  let S := frontier A.carrier ∩ frontier C.carrier
  let T := frontier B.carrier ∩ frontier C.carrier
  have hS : SurfaceComplex S := .inter (.boundary A) (.boundary C)
  have hT : SurfaceComplex T := .inter (.boundary B) (.boundary C)
  let := (SurfaceComplex.inter hS hT).finite_components
  have meet : S ∩ T = tripleBoundary A B C := by
    ext x
    simp only [S, T, tripleBoundary, Set.mem_inter_iff]
    tauto
  have join : (frontier A.carrier ∪ frontier B.carrier) ∩ frontier C.carrier = S ∪ T := by
    ext x
    simp only [S, T, Set.mem_union, Set.mem_inter_iff]
    tauto
  have h := (top.mv hS hT 0 (by decide)).some.rank_one
  have bound := component_nat_le (n := 32) (tripleBoundary_component_bound A B C)
  rw [meet] at h
  rw [join]
  change betti 1 (S ∪ T) ≤ betti 1 S + betti 1 T + 31
  omega

/-- The last trace meets the preceding two along a union of two triple sets. -/
private theorem three_traces (top : PolyhedralTopology) (A B C D : Polyhedron) :
    betti 1 ((frontier A.carrier ∪ frontier B.carrier ∪ frontier C.carrier) ∩ frontier D.carrier) ≤
      pairRank A D + pairRank B D + pairRank C D + 94 := by
  let S := (frontier A.carrier ∪ frontier B.carrier) ∩ frontier D.carrier
  let T := frontier C.carrier ∩ frontier D.carrier
  have hS : SurfaceComplex S := .inter (.union (.boundary A) (.boundary B)) (.boundary D)
  have hT : SurfaceComplex T := .inter (.boundary C) (.boundary D)
  let := (SurfaceComplex.inter hS hT).finite_components
  have meet : S ∩ T = tripleBoundary A C D ∪ tripleBoundary B C D := by
    ext x
    simp only [S, T, tripleBoundary, Set.mem_union, Set.mem_inter_iff]
    tauto
  have join : (frontier A.carrier ∪ frontier B.carrier ∪ frontier C.carrier) ∩
      frontier D.carrier = S ∪ T := by
    ext x
    simp only [S, T, Set.mem_union, Set.mem_inter_iff]
    tauto
  have bound : Nat.card (ConnectedComponents ↥(tripleBoundary A C D ∪ tripleBoundary B C D)) ≤ 64 := by
    apply component_nat_le
    calc
      _ ≤ _ := component_card_union_le (tripleBoundary A C D) (tripleBoundary B C D)
      _ ≤ (32 : Cardinal) + 32 :=
        add_le_add (tripleBoundary_component_bound A C D) (tripleBoundary_component_bound B C D)
      _ = 64 := by norm_num
  have h := (top.mv hS hT 0 (by decide)).some.rank_one
  have hfirst : betti 1 S ≤ pairRank A D + pairRank B D + 31 := two_traces top A B D
  rw [meet] at h
  rw [join]
  change betti 1 (S ∪ T) ≤ pairRank A D + pairRank B D + betti 1 T + 94
  omega

/-- Four single-boundary contributions and three reduced component estimates
give the constant 129. The remaining six terms retain their actual ranks. -/
theorem polyhedra_upper_bound_with_pair_ranks (top : PolyhedralTopology) (A B C D : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤
      ((129 + pairRankSum A B C D : ℕ) : Cardinal) := by
  let S := frontier A.carrier
  let T := frontier B.carrier
  let U := frontier C.carrier
  let V := frontier D.carrier
  have hS : SurfaceComplex S := .boundary A
  have hT : SurfaceComplex T := .boundary B
  have hU : SurfaceComplex U := .boundary C
  have hV : SurfaceComplex V := .boundary D
  have hAB := (top.mv hS hT 1 (by decide)).some.rank_two
  have hABC := (top.mv (.union hS hT) hU 1 (by decide)).some.rank_two
  have hABCD := (top.mv (.union (.union hS hT) hU) hV 1 (by decide)).some.rank_two
  have a : betti 2 S = 1 := boundary_betti_two top A
  have b : betti 2 T = 1 := boundary_betti_two top B
  have c : betti 2 U = 1 := boundary_betti_two top C
  have d : betti 2 V = 1 := boundary_betti_two top D
  have trC : betti 1 ((S ∪ T) ∩ U) ≤ pairRank A C + pairRank B C + 31 := two_traces top A B C
  have trD : betti 1 ((S ∪ T ∪ U) ∩ V) ≤ pairRank A D + pairRank B D + pairRank C D + 94 :=
    three_traces top A B C D
  change betti 2 (S ∪ T) ≤ betti 2 S + betti 2 T + pairRank A B at hAB
  have hbound : betti 2 (S ∪ T ∪ U ∪ V) ≤ 129 + pairRankSum A B C D := by
    unfold pairRankSum
    omega
  change Cardinal.mk (BoundedRegion (S ∪ T ∪ U ∪ V)) ≤ _
  rw [top.ambient (.union (.union (.union hS hT) hU) hV)]
  exact_mod_cast hbound

/-- A fourth polyhedron may vary freely when the three base-pair ranks
sum to at most 21. The rational witness has three base ranks equal to seven. -/
theorem extension_upper_bound_of_base_pair_sum (top : PolyhedralTopology) (A B C D : Polyhedron)
    (hbase : pairRank A B + pairRank A C + pairRank B C ≤ 21) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤ 183 := by
  have ad : pairRank A D ≤ 11 := pair_betti_one_le top A D
  have bd : pairRank B D ≤ 11 := pair_betti_one_le top B D
  have cd : pairRank C D ≤ 11 := pair_betti_one_le top C D
  have h : 129 + pairRankSum A B C D ≤ 183 := by
    unfold pairRankSum
    omega
  exact (polyhedra_upper_bound_with_pair_ranks top A B C D).trans (by exact_mod_cast h)

/-- For a fixed cube triple of total pair rank at most 21, every fourth
cube gives at most 183 bounded regions, for any center, size, and frame. -/
theorem fourth_cube_upper_bound_of_pair_ranks (top : PolyhedralTopology) (A B C : Cube)
    (hbase : pairRank A.toPolyhedron B.toPolyhedron +
      pairRank A.toPolyhedron C.toPolyhedron + pairRank B.toPolyhedron C.toPolyhedron ≤ 21)
    (D : Cube) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤ 183 := by
  simpa only [Cube.toPolyhedron_carrier] using
    extension_upper_bound_of_base_pair_sum top A.toPolyhedron B.toPolyhedron
      C.toPolyhedron D.toPolyhedron hbase

/-- The general pair-rank bound is eleven for each of the six pairs. -/
theorem polyhedra_upper_bound_of_topology (top : PolyhedralTopology) (A B C D : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤ 195 := by
  apply (polyhedra_upper_bound_with_pair_ranks top A B C D).trans
  have cap (X Y : Polyhedron) : pairRank X Y ≤ 11 := pair_betti_one_le top X Y
  have h : 129 + pairRankSum A B C D ≤ 195 := by
    unfold pairRankSum
    have := cap A B
    have := cap A C
    have := cap B C
    have := cap A D
    have := cap B D
    have := cap C D
    omega
  exact_mod_cast h

/-- Independent centers, edge lengths, and orthogonal frames are permitted. -/
theorem cubes_upper_bound_of_topology (top : PolyhedralTopology) (A B C D : Cube) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤ 195 := by
  simpa only [Cube.toPolyhedron_carrier] using
    polyhedra_upper_bound_of_topology top A.toPolyhedron B.toPolyhedron C.toPolyhedron D.toPolyhedron

/-- Number of the six pairs whose first Betti number is at most six. -/
def lowRankPairCount (A B C D : Polyhedron) : ℕ :=
  (if pairRank A B ≤ 6 then 1 else 0) + (if pairRank A C ≤ 6 then 1 else 0) +
  (if pairRank B C ≤ 6 then 1 else 0) + (if pairRank A D ≤ 6 then 1 else 0) +
  (if pairRank B D ≤ 6 then 1 else 0) + (if pairRank C D ≤ 6 then 1 else 0)

/-- Each pair of rank at most six saves at least five against the 195 ceiling. -/
theorem polyhedra_upper_bound_with_low_pairs (top : PolyhedralTopology) (A B C D : Polyhedron) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤
      ((195 - 5 * lowRankPairCount A B C D : ℕ) : Cardinal) := by
  have cap (X Y : Polyhedron) :
      pairRank X Y + 5 * (if pairRank X Y ≤ 6 then 1 else 0) ≤ 11 := by
    have h : pairRank X Y ≤ 11 := pair_betti_one_le top X Y
    split <;> omega
  have h : 129 + pairRankSum A B C D ≤ 195 - 5 * lowRankPairCount A B C D := by
    have := cap A B
    have := cap A C
    have := cap B C
    have := cap A D
    have := cap B D
    have := cap C D
    unfold pairRankSum lowRankPairCount
    omega
  exact (polyhedra_upper_bound_with_pair_ranks top A B C D).trans (by exact_mod_cast h)

/-- A configuration reaching the rational witness's count must have at least
four of its six pairs of first Betti number greater than six. -/
theorem low_pair_count_le_two_of_183 (top : PolyhedralTopology) (A B C D : Polyhedron)
    (h : (183 : Cardinal) ≤ Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier))) :
    lowRankPairCount A B C D ≤ 2 := by
  have hcard := h.trans (polyhedra_upper_bound_with_low_pairs top A B C D)
  have hnat : 183 ≤ 195 - 5 * lowRankPairCount A B C D := by exact_mod_cast hcard
  omega


/-- The six ranks, in the same order as `pairRankSum`. -/
def sixPairRanks (A B C D : Polyhedron) : List ℕ :=
  [pairRank A B, pairRank A C, pairRank B C, pairRank A D, pairRank B D, pairRank C D]

private theorem sum_le_of_rank_gap (ranks : List ℕ) (k : ℕ) (hk : k ≤ 11)
    (gap : ∀ r ∈ ranks, r ≤ k ∨ r = 11) :
    ranks.sum ≤ k * ranks.length + (11 - k) * ranks.count 11 := by
  induction ranks with
  | nil => simp
  | cons r rs ih =>
    have htail := ih (fun v hv => gap v (List.mem_cons_of_mem _ hv))
    have hr := gap r (by simp)
    by_cases h : r = 11
    · subst r
      simp [List.count_cons, Nat.mul_succ, Nat.mul_add, Nat.add_mul] at ⊢
      omega
    · have hr' : r ≤ k := hr.resolve_right h
      have hn : 11 ≠ r := Ne.symm h
      simp [List.count_cons, h, hn, Nat.mul_succ, Nat.mul_add] at ⊢
      omega

/-- The geometric pair-rank gap turns the count of rank-eleven pairs into a
region bound. The list records all six pairs even when two ranks coincide. -/
theorem polyhedra_upper_bound_of_rank_gap (top : PolyhedralTopology) (A B C D : Polyhedron)
    (k : ℕ) (hk : k ≤ 11) (gap : ∀ r ∈ sixPairRanks A B C D, r ≤ k ∨ r = 11) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤
      ((129 + 6 * k + (11 - k) * (sixPairRanks A B C D).count 11 : ℕ) : Cardinal) := by
  have hs := sum_le_of_rank_gap (sixPairRanks A B C D) k hk gap
  have hsum : (sixPairRanks A B C D).sum = pairRankSum A B C D := by
    simp [sixPairRanks, pairRankSum, Nat.add_assoc]
  rw [hsum] at hs
  have hlen : (sixPairRanks A B C D).length = 6 := rfl
  rw [hlen, Nat.mul_comm k 6] at hs
  have h : 129 + pairRankSum A B C D ≤
      129 + 6 * k + (11 - k) * (sixPairRanks A B C D).count 11 := by omega
  exact (polyhedra_upper_bound_with_pair_ranks top A B C D).trans (by exact_mod_cast h)

/-- Numerical assembly of the 189 bound. The general rank gap, the stronger
gap for four maximal pairs, and the geometric five-pair case are the inputs
proved in the paper. They are explicit hypotheses of this draft. -/
theorem upper_bound_189_of_paper_inputs (top : PolyhedralTopology) (A B C D : Polyhedron)
    (gap : ∀ r ∈ sixPairRanks A B C D, r ≤ 9 ∨ r = 11)
    (four : (sixPairRanks A B C D).count 11 = 4 →
      ∀ r ∈ sixPairRanks A B C D, r ≤ 7 ∨ r = 11)
    (many : 5 ≤ (sixPairRanks A B C D).count 11 →
      Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤ 183) :
    Cardinal.mk (BoundedRegion (surfaces A.carrier B.carrier C.carrier D.carrier)) ≤ 189 := by
  by_cases h : (sixPairRanks A B C D).count 11 ≤ 3
  · apply (polyhedra_upper_bound_of_rank_gap top A B C D 9 (by decide) gap).trans
    exact_mod_cast (show 129 + 6 * 9 + (11 - 9) * (sixPairRanks A B C D).count 11 ≤ 189 by omega)
  by_cases hfour : (sixPairRanks A B C D).count 11 = 4
  · apply (polyhedra_upper_bound_of_rank_gap top A B C D 7 (by decide) (four hfour)).trans
    rw [hfour]
    norm_num
  exact (many (by omega)).trans (by norm_num)

end

end CubeRegions.Four
