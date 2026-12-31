module

public import SigmaModel.Statements.FieldLimit.Coupling
public import SigmaModel.Statements.Field.Assembly
public import SigmaModel.Proofs.FieldLimit.Scale.Scale
public import SigmaModel.Proofs.Field.Laws.Past
public import SigmaModel.Proofs.FieldLimit.FDD.MeasurableSamples
public import SigmaModel.Proofs.FieldLimit.FDD.CostLimit

/-!
# FieldFDD (L8170–L8176, L8308–L8309)

The coupling for a growing window implies convergence against each bounded continuous test.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

namespace FieldFDDProof

private theorem profile_support {J : ℕ} {A K : ℝ} {f : Fin J → E2 → ℝ}
    (hf : IsFieldProfiles A K f) (hA : 0 < A) :
    ∀ i x, 2 * A < ‖x‖ → f i x = 0 := by
  intro i x hx
  by_contra hne
  have hs (j : Fin 2) : x j ^ 2 ≤ A ^ 2 := by
    have hb := hf.2.2.2.1 i x hne j
    calc
      x j ^ 2 = |x j| ^ 2 := (sq_abs _).symm
      _ ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hn := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hn
  nlinarith [hs 0, hs 1, mul_self_nonneg A]

private theorem profile_kernels {J : ℕ} {A K T : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) {f : Fin J → E2 → ℝ} {τ : Fin J → ℝ}
    (hA : 0 < A) (hT : 0 < T) (hf : IsFieldProfiles A K f)
    (ht : ∀ i, τ i ∈ Set.Icc 0 T) : ∀ i, MemLp (limitKernel h (τ i) (f i)) 2 volume := by
  obtain ⟨_, _, H⟩ := FieldPast.proof h hh T (2 * A) hT.le (by positivity)
  intro i
  have hs := profile_support hf hA i
  have hc : HasCompactSupport (f i) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (2 * A))
      (fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt (fun hn => hx (hs x hn))))
  have hm : MemLp (f i) 2 volume :=
    (hf.2.2.1 i).continuous.memLp_of_hasCompactSupport hc
  exact (H (f i) hm hs (τ i) (ht i)).1

private theorem cost_small (C K : ℝ) (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ r B m : ℝ, M ≤ r → M ≤ B → fieldMin r B ≤ m →
      1 ≤ m ∧ |C * fieldCouplingCost m (m ^ (1 / 32 : ℝ)) K J| ≤ δ := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (cost_tendsto C K J) δ hδ)
  let d := max 1 D
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).eventually_ge_atTop d)
  let M := max 2 (max d B₀)
  refine ⟨M, le_max_left _ _, ?_⟩
  intro r B m hr hB hm
  have hdr : d ≤ r := (le_max_left d B₀).trans ((le_max_right 2 _).trans hr)
  have hB₀B : B₀ ≤ B := (le_max_right d B₀).trans ((le_max_right 2 _).trans hB)
  have hdm : d ≤ m := (le_min hdr (hB₀ B hB₀B)).trans hm
  refine ⟨(le_max_left 1 D).trans hdm, ?_⟩
  have hb := hD m ((le_max_right 1 D).trans hdm)
  simpa [Real.dist_eq] using hb.le

end FieldFDDProof

open FieldFDDProof in
theorem FieldFDD.proof_of (coupling : FieldCoupling.Stmt) : FieldFDD.Stmt := by
  intro n hn a ha
  obtain ⟨L, hL, _, H⟩ := coupling n hn
  obtain ⟨β₀, hβ₀, H⟩ := H a ha
  obtain ⟨_, _, scale⟩ := FieldScale.proof n hn
  refine ⟨β₀, hβ₀, ?_⟩
  intro h hh T A hT hA J K f τ hf hτ Ω' _ P' _ E W hd G η hη
  obtain ⟨C, M, _, hM, H⟩ := H h hh T A hT hA
  have hEY := measurable_limit_pair hd h f τ (profile_kernels hh hA hT hf hτ)
  let ν : ProbabilityMeasure (Amb n × EuclideanSpace ℝ (Fin J × Fin n)) :=
    ⟨P'.map (fun o => (E o, fieldLimitSamples E W h f τ o)),
      (Measure.isProbabilityMeasure_map_iff hEY.aemeasurable).2 inferInstance⟩
  obtain ⟨δ, hδ, htest⟩ := field_test_of_small_cost ν G η hη
  obtain ⟨M₁, hM₁, hcost⟩ := cost_small C K J hδ
  refine ⟨max M M₁, hM.trans (le_max_left _ _), ?_⟩
  intro β R _ r B hr Ω _ P _ q hq
  have hrange : IsFieldRange n a β₀ M β R r B :=
    ⟨hr.1, hr.2.1, hr.2.2.1, (le_max_left _ _).trans hr.2.2.2.1,
      (le_max_left _ _).trans hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  have hr₁ := (le_max_right M M₁).trans hr.2.2.2.1
  have hB₁ := (le_max_right M M₁).trans hr.2.2.2.2.1
  have hm := (scale L (by omega) 2 le_rfl β r B (hM₁.trans hB₁) hr.2.2.2.2.2).2.1
  let m := fieldSide L r B
  obtain ⟨hm₁, hc⟩ := hcost r B m hr₁ hB₁ hm
  have hcouple := H β R r B hrange Ω P q hq Ω' P' E W hd J K
    (m ^ (1 / 32 : ℝ)) f τ hf hτ (Real.one_le_rpow hm₁ (by norm_num)) le_rfl
  have hEX := measurable_spin_pair β r B τ hh.smooth.continuous.measurable
    (fun i => (hf.2.2.1 i).continuous.measurable) q hq.measurable
  let μ : ProbabilityMeasure (Amb n × EuclideanSpace ℝ (Fin J × Fin n)) :=
    ⟨P.map (fun o => (anchorDir β r B h (fun u => q u o),
      fieldSpinSamples β r B h f τ (fun u => q u o))),
      (Measure.isProbabilityMeasure_map_iff hEX.aemeasurable).2 inferInstance⟩
  have ht := htest μ _ hc hcouple
  change |(∫ x, G x ∂P.map (fun o => (anchorDir β r B h (fun u => q u o),
      fieldSpinSamples β r B h f τ (fun u => q u o)))) -
    (∫ x, G x ∂P'.map (fun o => (E o, fieldLimitSamples E W h f τ o)))| ≤ η at ht
  rw [integral_map hEX.aemeasurable G.continuous.aestronglyMeasurable,
    integral_map hEY.aemeasurable G.continuous.aestronglyMeasurable] at ht
  exact ht

end SigmaModel
