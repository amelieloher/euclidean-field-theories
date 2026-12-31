module

public import SigmaModel.Statements.Loc.CoverAssembly

/-!
# LocRegionDifference, weighted component terms (L2919–L2930, L2956–L2958)

A vertex set carries its spanning-tree multiplicity and the product of its
label norms. Its weighted row is the tree bound at the specified root.
-/

public section

namespace SigmaModel.LocRegionDifference

open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G]

@[expose] noncomputable def treeLabelLoad (T : Periods G) (M : ℕ)
    (D : Finset (LocTreeVertex G)) : ℕ :=
  ∑ v ∈ D, match v with
    | .inl _ => 0
    | .inr l => T.load M l.1.1

@[expose] noncomputable def treeRegionSize (D : Finset (LocTreeVertex G)) : ℕ :=
  ∑ v ∈ D, match v with
    | .inl a => a.card
    | .inr _ => 0

@[expose] noncomputable def treeBaseWeight {n : ℕ} (K : WeightFamily ℝ n G)
    (D : Finset (LocTreeVertex G)) : ℝ :=
  (Bg.Polymer.spanningTreeCount
    ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce (D : Set (LocTreeVertex G))) : ℝ) *
      ∏ v ∈ D, match v with
        | .inl _ => 1
        | .inr l => locWeightSup K l.1.1 l.1.2

@[expose] noncomputable def treeDampedWeight {n : ℕ} (T : Periods G) (M : ℕ)
    (K : WeightFamily ℝ n G) (A₀ : ℝ) (D : Finset (LocTreeVertex G)) : ℝ :=
  treeBaseWeight K D * Real.exp (4 * treeLabelLoad T M D - A₀ * treeRegionSize D)

theorem treeDampedWeight_nonneg {n M : ℕ} {T : Periods G} {A₀ u ω : ℝ}
    {K : WeightFamily ℝ n G} (hK : K.IsRegular T M u 64 ω) (D : Finset (LocTreeVertex G)) :
    0 ≤ treeDampedWeight T M K A₀ D := by
  obtain ⟨N, hN, _⟩ := hK.bound
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun v _ => ?_))
    (Real.exp_pos _).le
  cases v with
  | inl _ => exact zero_le_one
  | inr l =>
      let P := l.1.1
      let J := l.1.2
      unfold locWeightSup
      rcases (Set.range fun q => |K P J q|).eq_empty_or_nonempty with he | ⟨v, q, hq⟩
      · simp [P, J, he]
      · have hv := abs_nonneg (K P J q)
        change |K P J q| = v at hq
        rw [hq] at hv
        exact hv.trans (le_csSup (⟨N P J, by
          rintro _ ⟨q', rfl⟩
          simpa only [Real.norm_eq_abs] using hN P J q'⟩) ⟨q, hq⟩)

theorem tree_root_majorant [Fintype G] {n M : ℕ} (T : Periods G)
    (K : WeightFamily ℝ n G) (A₀ : ℝ) (A : Finset (Finset G)) (a : Finset G) :
    (∑ D ∈ (locTreeVertices A).powerset.filter (fun D => a ∈ locTreeRegions D),
      treeDampedWeight T M K A₀ D) =
      locTreeSum A a (fun v => match v with
        | .inl R => Real.exp (-A₀ * R.card)
        | .inr l => Real.exp (4 * T.load M l.1.1) * locWeightSup K l.1.1 l.1.2) := by
  have hmem (D : Finset (LocTreeVertex G)) :
      a ∈ locTreeRegions D ↔ Sum.inl a ∈ D := by
    rw [locTreeRegions, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, ha⟩
      cases v with
      | inl R => simpa using (show a = R from Finset.mem_singleton.mp ha) ▸ hv
      | inr l => exact (Finset.notMem_empty _ ha).elim
    · intro h
      exact ⟨Sum.inl a, h, Finset.mem_singleton_self _⟩
  unfold locTreeSum
  simp only [hmem]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold treeDampedWeight treeBaseWeight treeLabelLoad treeRegionSize
  let load (v : LocTreeVertex G) : ℕ := match v with
    | .inl _ => 0
    | .inr l => T.load M l.1.1
  let size (v : LocTreeVertex G) : ℕ := match v with
    | .inl r => r.card
    | .inr _ => 0
  have hsum : (4 : ℝ) * ↑(∑ v ∈ D, load v) - A₀ * ↑(∑ v ∈ D, size v) =
      ∑ v ∈ D, match v with
        | .inl R => -A₀ * R.card
        | .inr l => 4 * T.load M l.1.1 := by
    simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases v <;> simp [load, size]
  have he := congrArg Real.exp hsum
  rw [Real.exp_sum] at he
  rw [show Real.exp (4 * ↑(∑ v ∈ D, load v) - A₀ * ↑(∑ v ∈ D, size v)) = _ from he,
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by cases v <;> simp [mul_comm]

omit [AddCommGroup G] in
theorem mem_treeRegions {a : Finset G} {D : Finset (LocTreeVertex G)} :
    a ∈ locTreeRegions D ↔ Sum.inl a ∈ D := by
  rw [locTreeRegions, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, ha⟩
    cases v with
    | inl R => simpa using (show a = R from Finset.mem_singleton.mp ha) ▸ hv
    | inr l => exact (Finset.notMem_empty _ ha).elim
  · intro h
    exact ⟨Sum.inl a, h, Finset.mem_singleton_self _⟩

omit [AddCommGroup G] in
theorem treeRegions_subset [Fintype G] {A : Finset (Finset G)}
    {D : Finset (LocTreeVertex G)} (hD : D ⊆ locTreeVertices A) :
    locTreeRegions D ⊆ A := by
  intro r hr
  have h := hD (mem_treeRegions.mp hr)
  simpa [locTreeVertices, Finset.mem_image] using h

omit [AddCommGroup G] in
theorem treeRegionSize_eq (D : Finset (LocTreeVertex G)) :
    treeRegionSize D = ∑ a ∈ locTreeRegions D, a.card := by
  induction D using Finset.induction_on with
  | empty => simp [treeRegionSize, locTreeRegions]
  | insert v D hv ih =>
      have hr : locTreeRegions (insert v D) =
          (match v with | .inl a => {a} | .inr _ => ∅) ∪ locTreeRegions D :=
        by cases v <;> simp [locTreeRegions, Finset.biUnion_insert]
      rw [treeRegionSize, Finset.sum_insert hv, ← treeRegionSize, ih, hr]
      cases v with
      | inl a =>
          rw [Finset.singleton_union, Finset.sum_insert (fun h => hv (mem_treeRegions.mp h))]
      | inr l => simp

omit [AddCommGroup G] in
theorem tree_has_paths (D : Finset (LocTreeVertex G))
    (hD : 0 < Bg.Polymer.spanningTreeCount
      ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce (D : Set (LocTreeVertex G)))) :
    ∀ v ∈ D, ∀ w ∈ D, Relation.ReflTransGen
      (fun v w => v ∈ D ∧ w ∈ D ∧ locTreeOverlap v w) v w := by
  let graph := (SimpleGraph.fromRel (locTreeOverlap (G := G))).induce (D : Set (LocTreeVertex G))
  obtain ⟨E, hE⟩ := Finset.card_pos.mp hD
  obtain ⟨hsub, ht⟩ := Finset.mem_filter.mp hE
  let T := SimpleGraph.fromEdgeSet (E : Set (Sym2 ↑(D : Set (LocTreeVertex G))))
  have hadj {v w} (h : T.Adj v w) : locTreeOverlap v.val w.val := by
    have hmem : s(v, w) ∈ E := by
      change (SimpleGraph.fromEdgeSet (E : Set (Sym2 _))).Adj v w at h
      rw [SimpleGraph.fromEdgeSet_adj] at h
      exact h.1
    have he := (Finset.mem_powerset.mp hsub) hmem
    have hg : graph.Adj v w := by simpa [graph] using he
    change (SimpleGraph.fromRel (locTreeOverlap (G := G))).Adj v.val w.val at hg
    obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hg
    · exact h
    · have symm (u z : LocTreeVertex G) : locTreeOverlap z u → locTreeOverlap u z := by
        cases u <;> cases z <;> simp [locTreeOverlap, Finset.inter_comm]
      exact symm _ _ h
  have convert_walk {v w} (p : T.Walk v w) : Relation.ReflTransGen
      (fun v w => v ∈ D ∧ w ∈ D ∧ locTreeOverlap v w) v.val w.val := by
    induction p with
    | nil => rfl
    | @cons x y z hxy p ih =>
        exact (Relation.ReflTransGen.single ⟨x.property, y.property, hadj hxy⟩).trans ih
  intro v hv w hw
  obtain ⟨p⟩ := ht.connected.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  exact convert_walk p

theorem tree_grouped_row [Fintype G] {n M : ℕ} (T : Periods G)
    (K : WeightFamily ℝ n G) (A₀ : ℝ) (A : Finset (Finset G))
    (hrow : ∀ a ∈ A, locTreeSum A a (fun v => match v with
      | .inl R => Real.exp (-A₀ * R.card)
      | .inr l => Real.exp (4 * T.load M l.1.1) * locWeightSup K l.1.1 l.1.2) ≤ 1 / 4)
    (a : Finset G) :
    (∑ U : Finset (Finset G), if a ∈ U then
       ∑ D ∈ (locTreeVertices A).powerset.filter (fun D => locTreeRegions D = U),
         treeDampedWeight T M K A₀ D else 0) ≤ 1 := by
  let F := (locTreeVertices A).powerset
  let w := treeDampedWeight T M K A₀
  have he : (∑ U : Finset (Finset G), if a ∈ U then
        ∑ D ∈ F.filter (fun D => locTreeRegions D = U), w D else 0) =
      ∑ D ∈ F.filter (fun D => a ∈ locTreeRegions D), w D := by
    rw [Finset.sum_filter, ← Finset.sum_fiberwise F locTreeRegions]
    refine Finset.sum_congr rfl fun U _ => ?_
    split
    · refine Finset.sum_congr rfl fun D hD => ?_
      rw [(Finset.mem_filter.mp hD).2, ite_eq_left (by assumption)]
    · symm
      refine Finset.sum_eq_zero fun D hD => ?_
      rw [(Finset.mem_filter.mp hD).2, ite_eq_right (by assumption)]
  rw [he]
  by_cases ha : a ∈ A
  · exact ((tree_root_majorant T K A₀ A a).trans_le (hrow a ha)).trans (by norm_num)
  · have hz : F.filter (fun D => a ∈ locTreeRegions D) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro D h
      obtain ⟨hD, hr⟩ := Finset.mem_filter.mp h
      exact ha (treeRegions_subset (Finset.mem_powerset.mp hD) hr)
    simp [F, hz]

end SigmaModel.LocRegionDifference

