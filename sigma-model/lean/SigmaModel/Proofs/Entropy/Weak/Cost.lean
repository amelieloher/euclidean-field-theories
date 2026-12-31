module

public import SigmaModel.Statements.Entropy.Moments
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moment bounds for coupling costs
Uniform integrability in P2:L5424, for EntropyWeakTransport and EntropyMeanTransport.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.EntropyWeak

/-- An upper bound on both marginal moments gives a cost bound for every coupling. -/
theorem coupling_cost_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] (π : Measure (E × E))
    (hπ : Bg.IsCoupling μ ν π) {k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hpk : p ≤ k)
    {C : ℝ≥0∞}
    (hC : (∫⁻ x, ‖x‖ₑ ^ k ∂μ) + (∫⁻ x, ‖x‖ₑ ^ k ∂ν) ≤ C) :
    (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤ 1 + 2 ^ k * C := by
  have : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff
    (μ := π) measurable_fst.aemeasurable).1 (hπ.1 ▸ inferInstanceAs
      (IsProbabilityMeasure μ))
  have hpt (z : E × E) : edist z.1 z.2 ^ p ≤
      1 + 2 ^ k * (‖z.1‖ₑ ^ k + ‖z.2‖ₑ ^ k) := by
    have hd : edist z.1 z.2 ≤ 2 * max ‖z.1‖ₑ ‖z.2‖ₑ := by
      rw [edist_eq_enorm_sub, two_mul]
      exact enorm_sub_le.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
    by_cases h : edist z.1 z.2 ≤ 1
    · exact (ENNReal.rpow_le_rpow h hp).trans (by simp)
    · have hk : edist z.1 z.2 ^ p ≤ edist z.1 z.2 ^ k := by
        rw [← ENNReal.rpow_natCast]
        exact ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hpk
      refine hk.trans ((pow_le_pow_left' hd k).trans ?_)
      rw [mul_pow, ← ENNReal.rpow_natCast (max _ _), ENNReal.max_rpow (by positivity),
        ENNReal.rpow_natCast, ENNReal.rpow_natCast]
      exact (mul_le_mul' le_rfl (max_le le_self_add le_add_self)).trans (by simp)
  have hf : Measurable (fun x : E => ‖x‖ₑ ^ k) := measurable_enorm.pow_const k
  calc
    _ ≤ ∫⁻ z, 1 + 2 ^ k * (‖z.1‖ₑ ^ k + ‖z.2‖ₑ ^ k) ∂π := lintegral_mono hpt
    _ = 1 + 2 ^ k * ((∫⁻ x, ‖x‖ₑ ^ k ∂μ) + ∫⁻ x, ‖x‖ₑ ^ k ∂ν) := by
      have hf₁ : Measurable (fun z : E × E => ‖z.1‖ₑ ^ k) := hf.comp measurable_fst
      have hf₂ : Measurable (fun z : E × E => ‖z.2‖ₑ ^ k) := hf.comp measurable_snd
      have hfa : Measurable (fun z : E × E => ‖z.1‖ₑ ^ k + ‖z.2‖ₑ ^ k) :=
        hf₁.add hf₂
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul _ hfa, lintegral_add_left hf₁]
      have h₁ := lintegral_map (μ := π) hf measurable_fst
      have h₂ := lintegral_map (μ := π) hf measurable_snd
      rw [hπ.1] at h₁
      rw [hπ.2] at h₂
      rw [← h₁, ← h₂]
      simp
    _ ≤ _ := by gcongr

/-- The ENNReal moment bound corresponding to a sum of integrable norm powers. -/
theorem enorm_moments_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : Measure E) (k : ℕ) (C : ℝ)
    (hμ : Integrable (fun x => ‖x‖ ^ k) μ)
    (hν : Integrable (fun x => ‖x‖ ^ k) ν)
    (hC : (∫ x, ‖x‖ ^ k ∂μ) + (∫ x, ‖x‖ ^ k ∂ν) ≤ C) :
    (∫⁻ x, ‖x‖ₑ ^ k ∂μ) + (∫⁻ x, ‖x‖ₑ ^ k ∂ν) ≤ ENNReal.ofReal C := by
  have h (ρ : Measure E) (hi : Integrable (fun x => ‖x‖ ^ k) ρ) :
      ENNReal.ofReal (∫ x, ‖x‖ ^ k ∂ρ) = ∫⁻ x, ‖x‖ₑ ^ k ∂ρ := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
      (fun x => pow_nonneg (norm_nonneg x) k))]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← h μ hμ, ← h ν hν, ← ENNReal.ofReal_add
    (integral_nonneg (fun x => pow_nonneg (norm_nonneg x) k))
    (integral_nonneg (fun x => pow_nonneg (norm_nonneg x) k))]
  exact ENNReal.ofReal_le_ofReal hC

/-- A small exceptional probability and a bounded second moment of the cost
control its total expectation. -/
theorem cost_le_of_small_exception {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (π : Measure (X × X)) [IsProbabilityMeasure π] {p r : ℝ} (hp : 0 ≤ p)
    {B η : ℝ≥0∞}
    (hB : (∫⁻ z, edist z.1 z.2 ^ (2 * p) ∂π) ≤ B)
    (hη : π {z | r ≤ dist z.1 z.2} ≤ η) :
    (∫⁻ z, edist z.1 z.2 ^ p ∂π) ≤
      ENNReal.ofReal r ^ p + B ^ (1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) := by
  let A : Set (X × X) := {z | r ≤ dist z.1 z.2}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_dist.measurable
  let f : X × X → ℝ≥0∞ := fun z => edist z.1 z.2 ^ p
  have hf : Measurable f := ENNReal.continuous_rpow_const.measurable.comp measurable_edist
  have h₂ : (∫⁻ z in A, f z ^ (2 : ℝ) ∂π) ≤ B := by
    refine (lintegral_mono' Measure.restrict_le_self ?_).trans hB
    intro z
    dsimp [f]
    rw [← ENNReal.rpow_mul, mul_comm p]
  have hlarge : (∫⁻ z in A, f z ∂π) ≤ B ^ (1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (π.restrict A)
      Real.HolderConjugate.two_two hf.aemeasurable (g := fun _ => 1) aemeasurable_const
    have h' : (∫⁻ z in A, f z ∂π) ≤
        (∫⁻ z in A, f z ^ (2 : ℝ) ∂π) ^ (1 / 2 : ℝ) * (π A) ^ (1 / 2 : ℝ) := by
      simpa [Measure.restrict_apply, MeasurableSet.univ] using h
    exact h'.trans (mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num))
      (ENNReal.rpow_le_rpow hη (by norm_num)))
  have hsmall : (∫⁻ z in Aᶜ, f z ∂π) ≤ ENNReal.ofReal r ^ p := by
    calc
      _ ≤ ∫⁻ _z in Aᶜ, ENNReal.ofReal r ^ p ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hA.compl] with z hz
        have hd : dist z.1 z.2 < r := lt_of_not_ge hz
        exact ENNReal.rpow_le_rpow (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd.le) hp
      _ = ENNReal.ofReal r ^ p * π Aᶜ := by simp [lintegral_const]
      _ ≤ _ := mul_le_of_le_one_right' prob_le_one
  rw [← lintegral_add_compl f hA]
  exact (add_le_add hlarge hsmall).trans_eq (add_comm _ _)

end SigmaModel.EntropyWeak
