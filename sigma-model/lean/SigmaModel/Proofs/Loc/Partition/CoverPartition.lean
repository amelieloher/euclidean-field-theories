module

public import SigmaModel.Proofs.Loc.Partition.Selections
public import SigmaModel.Proofs.Loc.Partition.Bounds
public import SigmaModel.Proofs.Loc.Regions.RegionGeometry

/-!
`LocCoverPartition` (L2884, L2897–L2912, L2960). The coefficients use signed
connected edge choices with compulsory incidences. A spanning forest of the
compulsory edges supplies the fixed part of the greedy tree comparison.
-/

public section

noncomputable section

open scoped Classical

local instance (priority := 2000) {X : Type} : DecidableEq X :=
  fun a b => Classical.propDecidable (a = b)

namespace SigmaModel
namespace LocPartitionProof

open Finset SimpleGraph

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

private def coefficient (T : Periods G) (u : ℝ) (A : Finset (Finset G))
    (K : WeightFamily ℝ n G) (fill : Finset G → Config G n → Config G n)
    (D : Finset (LocTreeVertex G)) (q : Config G n) : ℝ :=
  componentCoeff (incidences T A) labelClash (labelValue T A K fill q) (regionTest T u q) D

omit [Fintype G] in
private theorem regionTest_congr {T : Periods G} {q q' : Config G n} {u : ℝ}
    {a : Finset G} {L : Finset (LocCoverLabel G)}
    (h : ∀ e, e.1 ∈ a → T.tip e ∈ a → T.diff q e = T.diff q' e) :
    regionTest T u q a L = regionTest T u q' a L := by
  unfold regionTest
  apply if_congr _ rfl rfl
  exact forall_congr' (fun e => imp_congr_right fun hx => imp_congr_right fun hy => by
    rw [h e hx hy])

private theorem coefficient_local {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) {A : Finset (Finset G)}
    (hd : (A : Set (Finset G)).PairwiseDisjoint id)
    {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a))
    {D : Finset (LocTreeVertex G)} {q q' : Config G n}
    (heq : Set.EqOn q q' (locTreeReadout T A D)) :
    coefficient T u A K fill D q = coefficient T u A K fill D q' := by
  unfold coefficient componentCoeff
  split
  · congr 1
    unfold componentMass
    refine prod_congr rfl fun v hv => ?_
    cases v with
    | inl a =>
      apply regionTest_congr
      intro e hx hy
      have hx' := heq (show e.1 ∈ locTreeReadout T A D from ⟨Sum.inl a, hv, hx⟩)
      have hy' := heq (show T.tip e ∈ locTreeReadout T A D from ⟨Sum.inl a, hv, hy⟩)
      unfold Periods.diff
      rw [hx', hy']
    | inr l =>
      change labelValue T A K fill q l = labelValue T A K fill q' l
      by_cases hgood : goodLabel T A l
      · simp only [labelValue, ite_eq_left hgood]
        apply congrArg (fun r : ℝ => (-1 : ℝ) ^ (l.2.1.card - l.2.2.card) * r)
        apply weight_readout hK hd hfill l.1.1 l.1.2 _ _ (fun _ _ => Iff.rfl)
        intro x hx
        apply heq
        refine ⟨Sum.inr l, hv, ?_⟩
        rcases hx with hx | hx
        · exact Or.inl hx
        · obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.mp hx
          exact Or.inr ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, h⟩
      · simp only [labelValue, ite_eq_right hgood]
  · rfl

private theorem coeff_zero_of_bad {T : Periods G} {u : ℝ} {A : Finset (Finset G)}
    {K : WeightFamily ℝ n G} {fill : Finset G → Config G n → Config G n}
    {D : Finset (LocTreeVertex G)} {q : Config G n}
    {l : LocCoverLabel G} (hl : Sum.inr l ∈ D) (h : ¬ goodLabel T A l) :
    coefficient T u A K fill D q = 0 := by
  unfold coefficient componentCoeff
  split
  · unfold componentMass
    rw [prod_eq_zero hl (show labelValue T A K fill q l = 0 by simp [labelValue, h]), mul_zero]
  · rfl

omit [Fintype G] in
private theorem graph_comparison {T : Periods G} {A : Finset (Finset G)}
    (D : Finset (LocTreeVertex G)) (h : ∀ l, Sum.inr l ∈ D → goodLabel T A l) :
    (componentGraph (incidences T A) labelClash).induce (D : Set (LocTreeVertex G)) ≤
      (SimpleGraph.fromRel (locTreeOverlap (G := G))).induce (D : Set (LocTreeVertex G)) := by
  intro ⟨v, hv⟩ ⟨w, hw⟩ hadj
  change (componentGraph (incidences T A) labelClash).Adj v w at hadj
  apply SimpleGraph.induce_adj.mpr
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨hadj.ne, Or.inl ?_⟩
  cases v <;> cases w <;>
    simp [componentGraph, incidenceGraph, clashGraph, SimpleGraph.fromRel_adj] at hadj
  · rename_i a l
    exact (mem_filter.mp (goodLabel_touches (h l hw) hadj)).2
  · rename_i l a
    exact (mem_filter.mp (goodLabel_touches (h l hv) hadj)).2
  · rename_i l k
    have hc : labelClash l k := hadj.2.elim id (fun h hd => h hd.symm)
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp hc
    exact ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩

omit [Fintype G] in
private theorem weightSup_bound {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n) :
    |K P J q| ≤ locWeightSup K P J := by
  obtain ⟨N, hN, _⟩ := hK.bound
  unfold locWeightSup
  refine le_csSup ?_ (Set.mem_range_self q)
  exact ⟨N P J, by rintro _ ⟨q', rfl⟩; simpa only [Real.norm_eq_abs] using hN P J q'⟩

omit [Fintype G] in
private theorem mass_bound {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) (A : Finset (Finset G))
    (fill : Finset G → Config G n → Config G n) (D : Finset (LocTreeVertex G))
    (q : Config G n) :
    |componentMass (incidences T A) (labelValue T A K fill q) (regionTest T u q) D| ≤
      ∏ v ∈ D, match v with
        | .inl _ => 1
        | .inr l => locWeightSup K l.1.1 l.1.2 := by
  unfold componentMass
  rw [Finset.abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun v _ => ?_)
  cases v with
  | inl a =>
    change |regionTest T u q a _| ≤ 1
    unfold regionTest
    split <;> norm_num
  | inr l =>
    change |labelValue T A K fill q l| ≤ locWeightSup K l.1.1 l.1.2
    by_cases hgood : goodLabel T A l
    · simp only [labelValue, ite_eq_left hgood, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      exact weightSup_bound hK _ _ _
    · simp only [labelValue, ite_eq_right hgood, abs_zero]
      exact (abs_nonneg (K l.1.1 l.1.2 q)).trans (weightSup_bound hK _ _ q)

private theorem coefficient_bound {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ}
    {u s ω : ℝ} (hK : K.IsRegular T M u s ω) (A : Finset (Finset G))
    (fill : Finset G → Config G n → Config G n) (D : Finset (LocTreeVertex G))
    (q : Config G n) :
    |coefficient T u A K fill D q| ≤
      (Bg.Polymer.spanningTreeCount
        ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce (D : Set _)) : ℝ) *
      ∏ v ∈ D, match v with
        | .inl _ => 1
        | .inr l => locWeightSup K l.1.1 l.1.2 := by
  let w (v : LocTreeVertex G) : ℝ := match v with
    | .inl _ => 1
    | .inr l => locWeightSup K l.1.1 l.1.2
  have hwn (v : LocTreeVertex G) : 0 ≤ w v := by
    cases v with
    | inl => exact zero_le_one
    | inr l => exact (abs_nonneg (K l.1.1 l.1.2 q)).trans (weightSup_bound hK _ _ q)
  change _ ≤ _ * ∏ v ∈ D, w v
  have hrhs : 0 ≤ (Bg.Polymer.spanningTreeCount
      ((SimpleGraph.fromRel (locTreeOverlap (G := G))).induce (D : Set _)) : ℝ) *
      ∏ v ∈ D, w v := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun v _ => hwn v))
  by_cases hgood : ∀ l, Sum.inr l ∈ D → goodLabel T A l
  · unfold coefficient componentCoeff
    split
    · rename_i hd
      rw [abs_mul]
      refine mul_le_mul ?_ (mass_bound hK A fill D q) (abs_nonneg _) (Nat.cast_nonneg _)
      have hb := (signedConnected_bound (componentGraph (incidences T A) labelClash)
        (incidenceGraph (incidences T A)) le_sup_left hd.1).trans
        (spanningTreeCount_mono (graph_comparison D hgood))
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hb
    · rwa [abs_zero]
  · push Not at hgood
    obtain ⟨l, hl, hn⟩ := hgood
    rwa [coeff_zero_of_bad hl hn, abs_zero]

omit [AddCommGroup G] [Fintype G] in
private theorem mem_treeRegions {D : Finset (LocTreeVertex G)} {a : Finset G} :
    a ∈ locTreeRegions D ↔ Sum.inl a ∈ D := by
  unfold locTreeRegions
  rw [@Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, ha⟩
    cases v with
    | inl b => exact (mem_singleton.mp ha).symm ▸ hv
    | inr l => exact (notMem_empty a ha).elim
  · exact fun h => ⟨Sum.inl a, h, mem_singleton_self a⟩

private theorem sum_on_vertices {T : Periods G} {u : ℝ} {A U : Finset (Finset G)}
    (hU : U ⊆ A) (K : WeightFamily ℝ n G) (fill : Finset G → Config G n → Config G n)
    (q : Config G n) :
    (∑ D ∈ univ.filter (fun D : Finset (LocTreeVertex G) => D.toLeft = U),
      coefficient T u A K fill D q) =
      ∑ D ∈ (locTreeVertices A).powerset.filter (fun D => locTreeRegions D = U),
        coefficient T u A K fill D q := by
  have hregions (D : Finset (LocTreeVertex G)) : locTreeRegions D = D.toLeft := by
    ext a
    exact mem_treeRegions.trans mem_toLeft.symm
  simp_rw [hregions]
  symm
  refine sum_subset (fun D hD => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hD).2⟩) ?_
  intro D hD hn
  by_contra hz
  apply hn
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, (mem_filter.mp hD).2⟩
  rintro (a | l) hv
  · apply mem_union_left
    exact mem_image_of_mem _ (hU ((mem_filter.mp hD).2 ▸ mem_toLeft.mpr hv))
  · exact goodLabel_vertex (by by_contra hb; exact hz (coeff_zero_of_bad hv hb))

private theorem cover_identity {T : Periods G} {K : WeightFamily ℝ n G} {M : ℕ} {u s ω : ℝ}
    (hK : K.IsRegular T M u s ω) {A S : Finset (Finset G)} (hS : S ⊆ A)
    (hd : (A : Set (Finset G)).PairwiseDisjoint id)
    {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a))
    {q : Config G n} (hlong : ∀ e, u < ‖T.diff (field A fill S q) e‖ ↔
      u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a) :
    locRegionCover T K u A fill q S = locPartitionSum (fun U =>
      ∑ D ∈ (locTreeVertices A).powerset.filter (fun D => locTreeRegions D = U),
        coefficient T u A K fill D q) S := by
  rw [cover_as_labels hK hd hS hfill hlong, label_sum_as_components hS K u fill q]
  unfold locPartitionSum
  refine sum_congr rfl fun π hπ => prod_congr rfl fun U hU => ?_
  exact sum_on_vertices ((part_subset hπ hU).trans hS) K fill q

end LocPartitionProof

open LocPartitionProof

theorem LocCoverPartition.proof : LocCoverPartition.Stmt := by
  intro G _ _ T n M m _ u ε ω hu hε hε1 hm K hK base A fill hlocal hfill
  dsimp only
  obtain ⟨_, _, hgeometry⟩ := LocRegionGeometry.proof
  obtain ⟨_, hsep, hmarks⟩ := hgeometry T (locMarks T base ε u) m hm
  have hd := disjoint_of_separated hsep
  refine ⟨coefficient T u A K fill, ?_, ?_, ?_⟩
  · intro D _ q q' _ _ heq
    exact coefficient_local hK hd hlocal heq
  · intro D _ q _
    exact coefficient_bound hK A fill D q
  · intro q hq S hS
    have hfilled : ∀ a ∈ A, T.IsShortFilling a u q (fill a q) := hfill q hq
    have hlong (e : EdgeOf G) : u < ‖T.diff (field A fill S q) e‖ ↔
        u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a :=
      long_field_iff (T := T) (A := A) (S := S) hm hsep hε hε1 hu hq hmarks hfilled hS e
    have h := cover_identity (T := T) (A := A) (S := S) hK hS hd hlocal hlong
    refine h.trans ?_
    refine congrArg (fun C : Finset (Finset G) → ℝ => locPartitionSum C S) ?_
    funext U
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext D
    simp only [@Finset.mem_filter]

end SigmaModel


