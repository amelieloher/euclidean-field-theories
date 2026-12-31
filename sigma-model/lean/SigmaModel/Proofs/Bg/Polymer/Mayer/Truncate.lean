module

public import SigmaModel.Statements.Bg.Polymer.MayerUrsell
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite-label restrictions for MayerUrsell

Both absolutely summable expansions pass to the finite-label limit of L1739.
-/

public section

open scoped BigOperators Classical
open Filter Function Finset

namespace SigmaModel.Bg.Mayer

open Polymer

variable {P B I : Type*}

private theorem tendsto_restricted_sum (labels : I → Finset P) (f : I → ℂ)
    (hf : Summable (fun i => ‖f i‖)) :
    Tendsto (fun S : Finset P => ∑' i, if labels i ⊆ S then f i else 0)
      atTop (nhds (∑' i, f i)) := by
  refine tendsto_tsum_of_dominated_convergence hf (fun i => ?_) ?_
  · refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (labels i)).mono (fun S hS => ?_))
    exact ite_eq_left hS
  · exact Eventually.of_forall (fun S i => by split_ifs <;> simp)

private theorem tsum_restrict {J : Type*} (e : J ↪ I) (Q : I → Prop) [DecidablePred Q]
    (hrange : ∀ x, x ∈ Set.range e ↔ Q x) (f : I → ℂ) :
    (∑' j, f (e j)) = ∑' i, if Q i then f i else 0 := by
  calc
    _ = ∑' i : Set.range e, f i := (Equiv.ofInjective e e.injective).tsum_eq (fun i => f i)
    _ = _ := by
      rw [_root_.tsum_subtype]
      exact tsum_congr (fun i => by simp only [Set.indicator, hrange])

private noncomputable def selectionInclusion (S : Finset P) : Finset S ↪ Finset P :=
  (mapEmbedding (Embedding.subtype (· ∈ S))).toEmbedding

private theorem selectionInclusion_range (S D : Finset P) :
    D ∈ Set.range (selectionInclusion S) ↔ D ⊆ S := by
  constructor
  · rintro ⟨D, rfl⟩ p hp
    obtain ⟨q, _, rfl⟩ := mem_map.mp hp
    exact q.property
  · intro hD
    refine ⟨D.subtype (· ∈ S), ?_⟩
    change (D.subtype (· ∈ S)).map (Embedding.subtype (· ∈ S)) = D
    rw [Finset.subtype_map, filter_eq_self.mpr hD]

private theorem gasWeight_inclusion (S : Finset P) (supp : P → Finset B)
    (z : P → ℂ) (D : Finset S) :
    gasWeight (supp ∘ Subtype.val) (z ∘ Subtype.val) D =
      gasWeight supp z (selectionInclusion S D) := by
  let e : S ↪ P := Embedding.subtype (· ∈ S)
  change gasWeight (supp ∘ e) (z ∘ e) D = gasWeight supp z (D.map e)
  have hd : pairwiseDisjoint supp (D.map e) ↔ pairwiseDisjoint (supp ∘ e) D := by
    constructor
    · intro h p hp q hq hpq
      exact h _ (mem_map_of_mem e hp) _ (mem_map_of_mem e hq) (e.injective.ne hpq)
    · intro h p hp q hq hpq
      obtain ⟨p, hp', rfl⟩ := mem_map.mp hp
      obtain ⟨q, hq', rfl⟩ := mem_map.mp hq
      exact h _ hp' _ hq' (ne_of_apply_ne e hpq)
  simp only [gasWeight, hd, prod_map, Function.comp_apply]

/-- Restricted gas sums converge to the full gas sum. -/
theorem tendsto_gas_restrict (supp : P → Finset B) (z : P → ℂ)
    (h : Summable (fun D => ‖gasWeight supp z D‖)) :
    Tendsto (fun S : Finset P => ∑' D : Finset S, gasWeight (supp ∘ Subtype.val)
      (z ∘ Subtype.val) D) atTop (nhds (∑' D, gasWeight supp z D)) := by
  have he (S : Finset P) :
      (∑' D : Finset S, gasWeight (supp ∘ Subtype.val) (z ∘ Subtype.val) D) =
        ∑' D, if D ⊆ S then gasWeight supp z D else 0 := by
    simp only [gasWeight_inclusion]
    exact tsum_restrict (selectionInclusion S) (· ⊆ S) (selectionInclusion_range S)
      (gasWeight supp z)
  simp_rw [he]
  exact tendsto_restricted_sum id _ h

private noncomputable def tupleInclusion (S : Finset P) : Tuple S ↪ Tuple P where
  toFun c := ⟨c.1, fun i => (c.2 i : P)⟩
  inj' := by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    cases congrArg Sigma.fst h
    have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg (Sigma.mk n) (funext fun i => Subtype.ext (congrFun he i))

private theorem tupleInclusion_range (S : Finset P) (c : Tuple P) :
    c ∈ Set.range (tupleInclusion S) ↔ (univ.image c.2) ⊆ S := by
  constructor
  · rintro ⟨⟨n, x⟩, rfl⟩ p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact (x i).property
  · intro hc
    exact ⟨⟨c.1, fun i => ⟨c.2 i, hc (mem_image_of_mem _ (mem_univ i))⟩⟩, rfl⟩

private theorem clusterWeight_inclusion (S : Finset P) (supp : P → Finset B)
    (z : P → ℂ) (c : Tuple S) :
    clusterWeight (supp ∘ Subtype.val) (fun d => ∏ i, z (d.2 i)) c =
      clusterWeight supp (fun d => ∏ i, z (d.2 i)) (tupleInclusion S c) := rfl

/-- Restricting the cluster series to finitely many labels preserves absolute summability. -/
theorem summable_cluster_restrict (supp : P → Finset B) (z : P → ℂ) (S : Finset P)
    (h : Summable (fun c => ‖clusterWeight supp (fun d => ∏ i, z (d.2 i)) c‖)) :
    Summable (fun c : Tuple S =>
      ‖clusterWeight (supp ∘ Subtype.val) (fun d => ∏ i, z (d.2 i)) c‖) := by
  refine (h.comp_injective (tupleInclusion S).injective).congr (fun c => ?_)
  exact congrArg norm (clusterWeight_inclusion S supp z c).symm

private theorem clusterSum_restrict (supp : P → Finset B) (z : P → ℂ) (S : Finset P) :
    (∑' c : Tuple S, clusterWeight (supp ∘ Subtype.val) (fun d => ∏ i, z (d.2 i)) c) =
      ∑' c : Tuple P, if (univ.image c.2) ⊆ S then
        clusterWeight supp (fun d => ∏ i, z (d.2 i)) c else 0 := by
  let W : Tuple P → ℂ := clusterWeight supp (fun d => ∏ i, z (d.2 i))
  let Q : Tuple P → Prop := fun c => (univ.image c.2) ⊆ S
  calc
    _ = ∑' c : Tuple S, W (tupleInclusion S c) :=
      tsum_congr (clusterWeight_inclusion S supp z)
    _ = _ := tsum_restrict (tupleInclusion S) Q (tupleInclusion_range S) W

/-- Restricted cluster sums converge to the full cluster sum. -/
theorem tendsto_cluster_restrict (supp : P → Finset B) (z : P → ℂ)
    (h : Summable (fun c => ‖clusterWeight supp (fun d => ∏ i, z (d.2 i)) c‖)) :
    Tendsto (fun S : Finset P => ∑' c : Tuple S, clusterWeight (supp ∘ Subtype.val)
      (fun d => ∏ i, z (d.2 i)) c) atTop
      (nhds (∑' c, clusterWeight supp (fun d => ∏ i, z (d.2 i)) c)) := by
  let W : Tuple P → ℂ := clusterWeight supp (fun d => ∏ i, z (d.2 i))
  let labels : Tuple P → Finset P := fun c => univ.image c.2
  have hlim := tendsto_restricted_sum labels W h
  exact hlim.congr' (Eventually.of_forall (fun S => (clusterSum_restrict supp z S).symm))

end SigmaModel.Bg.Mayer
