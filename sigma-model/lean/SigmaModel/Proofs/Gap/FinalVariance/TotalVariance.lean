module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The law of total variance for a finite mixture of probability laws

General facts used for `GapFinalVariance` (P2:L6181–6185): for a probability law `ρ` and a
bounded test, the second moment about any point splits into the variance and the squared
distance of the mean to that point; integrating this over a finite measure splits the second
moment of a mixture into the mean conditional variance and the variance of the conditional mean.
-/

public section

open MeasureTheory

namespace SigmaModel.GapFinalVariance

/-- The second moment about `m` of a bounded test under a probability law. -/
theorem integral_norm_sub_sq_split {Γ : Type*} [MeasurableSpace Γ] (ρ : Measure Γ)
    [IsProbabilityMeasure ρ] {h : Γ → ℂ} (hh : Measurable h) {C : ℝ} (hC : ∀ γ, ‖h γ‖ ≤ C)
    (m : ℂ) :
    ∫ γ, ‖h γ - m‖ ^ 2 ∂ρ =
      (∫ γ, ‖h γ - ∫ η, h η ∂ρ‖ ^ 2 ∂ρ) + ‖(∫ η, h η ∂ρ) - m‖ ^ 2 := by
  set a := ∫ η, h η ∂ρ with ha
  have hi : Integrable h ρ := Integrable.of_bound hh.aestronglyMeasurable C (.of_forall hC)
  have hd : Integrable (fun γ => h γ - a) ρ := hi.sub (integrable_const _)
  have h2 : Integrable (fun γ => ‖h γ - a‖ ^ 2) ρ := by
    refine Integrable.of_bound
      ((hh.sub_const a).norm.pow_const 2).aestronglyMeasurable ((C + ‖a‖) ^ 2)
      (.of_forall fun γ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hC γ) le_rfl)) 2
  have hc : Integrable (fun γ => 2 * inner ℝ (a - m) (h γ - a)) ρ :=
    (hd.const_inner (a - m)).const_mul 2
  have h0 : ∫ γ, (h γ - a) ∂ρ = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, ← ha,
      sub_self]
  have e : (fun γ => ‖h γ - m‖ ^ 2) =
      fun γ => ‖h γ - a‖ ^ 2 + 2 * inner ℝ (a - m) (h γ - a) + ‖a - m‖ ^ 2 := by
    funext γ
    have : h γ - m = (h γ - a) + (a - m) := by ring
    rw [this, norm_add_sq_real, real_inner_comm]
  have h12 : Integrable (fun γ => ‖h γ - a‖ ^ 2 + 2 * inner ℝ (a - m) (h γ - a)) ρ :=
    h2.add hc
  rw [e, integral_add h12 (integrable_const _), integral_add h2 hc, integral_const_mul,
    integral_inner hd, h0, inner_zero_right, mul_zero, add_zero, integral_const, probReal_univ,
    one_smul]

/-- The mean conditional variance is the loss of variance under conditional means. The laws
`π q` are probability laws for almost every `q`; the hypotheses `hV` and `hg` are the
integrability of the second moment and of the conditional mean, and `T` bounds the
conditional variance. -/
theorem variance_loss_bounds {A Γ : Type*} [MeasurableSpace A] [MeasurableSpace Γ]
    (ν : Measure A) [IsFiniteMeasure ν] (π : A → Measure Γ) (h : A → Γ → ℂ)
    {C : ℝ} (hC : ∀ q γ, ‖h q γ‖ ≤ C) (m : ℂ) {V W : ℝ}
    (hV : Integrable (fun q => ∫ γ, ‖h q γ - m‖ ^ 2 ∂π q) ν)
    (hg : AEStronglyMeasurable (fun q => ∫ γ, h q γ ∂π q) ν)
    (hVval : V = ∫ q, ∫ γ, ‖h q γ - m‖ ^ 2 ∂π q ∂ν)
    (hWval : W = ∫ q, ‖(∫ γ, h q γ ∂π q) - m‖ ^ 2 ∂ν)
    {T : A → ℝ} (hT : Integrable T ν)
    (hpt : ∀ᵐ q ∂ν, IsProbabilityMeasure (π q) ∧ Measurable (h q) ∧
      (∫ γ, ‖h q γ - ∫ η, h q η ∂π q‖ ^ 2 ∂π q) ≤ T q) :
    0 ≤ V - W ∧ V - W ≤ ∫ q, T q ∂ν := by
  have hW : Integrable (fun q => ‖(∫ γ, h q γ ∂π q) - m‖ ^ 2) ν := by
    refine Integrable.of_bound
      ((hg.sub aestronglyMeasurable_const).norm.pow 2) ((C + ‖m‖) ^ 2) ?_
    filter_upwards [hpt] with q hq
    have := hq.1
    have hb : ‖∫ γ, h q γ ∂π q‖ ≤ C := by
      refine (norm_integral_le_of_norm_le_const (.of_forall (hC q))).trans_eq ?_
      rw [probReal_univ, mul_one]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hb le_rfl)) 2
  have hsplit : ∀ᵐ q ∂ν, (∫ γ, ‖h q γ - m‖ ^ 2 ∂π q) - ‖(∫ γ, h q γ ∂π q) - m‖ ^ 2 =
      ∫ γ, ‖h q γ - ∫ η, h q η ∂π q‖ ^ 2 ∂π q := by
    filter_upwards [hpt] with q hq
    have := hq.1
    rw [integral_norm_sub_sq_split (π q) hq.2.1 (hC q) m, add_sub_cancel_right]
  have e : V - W = ∫ q, (∫ γ, ‖h q γ - ∫ η, h q η ∂π q‖ ^ 2 ∂π q) ∂ν := by
    rw [hVval, hWval, ← integral_sub hV hW]
    exact integral_congr_ae hsplit
  rw [e]
  refine ⟨integral_nonneg fun q => integral_nonneg fun γ => sq_nonneg _, ?_⟩
  exact integral_mono_ae ((hV.sub hW).congr hsplit) hT (hpt.mono fun q hq => hq.2.2)

end SigmaModel.GapFinalVariance
