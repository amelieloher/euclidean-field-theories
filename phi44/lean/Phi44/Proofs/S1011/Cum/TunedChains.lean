module

public import Phi44.Defs.S1011.Chains
public import Phi44.Defs.S1011.TwoTori
public import Phi44.Defs.S1011.Domains
import Phi44.Proofs.S1011.Qdiff.MatchedStep
import Phi44.Proofs.S12.Metric.TunedMoments

/-!
# The two tuned chains and their exponential moments

The law and moment premises used in Lemma 11.7, paper lines 3688–3690
and 3704–3708.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Cum

private theorem density_stepDomain {b N : ℕ} [NeZero b] [NeZero N] {H : TorusField (b * N) → ℝ}
    (hd : HasGibbsDensity H) (hH : Measurable H) :
    StepDomain b N H := by
  intro z
  refine hd.1.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · unfold stepKernel Matrix.mulVec dotProduct
    exact (hH.neg.sub (measurable_const.mul (Finset.measurable_sum _ fun y _ =>
      ((Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)).sub
        measurable_const).pow_const _))).exp.aestronglyMeasurable
  · rw [stepKernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun y _ => sq_nonneg _)))

private theorem transport_density {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N')
    (H : TorusField N → ℝ) (h : HasGibbsDensity H) :
    HasGibbsDensity (transportEnergy e H) := by
  subst N'
  exact h

/-- The flow on the larger torus, restricted to the window of levels. -/
theorem tuned_flow_chain {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) {M k n : ℕ}
    (hkn : k ≤ n) (hnM : n ≤ M) (hD : FlowInDomain D.b D.Q M (T.lam M) g) :
    IsChain D.b D.Q M k n (flowEnergy D.b D.Q M (T.lam M) g) := by
  refine ⟨hkn, hnM, fun i _ hi => hD.1 i (hi.trans hnM), ?_, ?_⟩
  · intro i _ hi
    rw [toStep, ← stepEnergy_eq _ _ _ _ _ _ (hi.trans_le hnM)]
    exact hD.2 i (hi.trans_le hnM)
  · intro i _ hi
    refine ⟨0, fun φ => ?_⟩
    rw [add_zero, toStep, ← stepEnergy_eq _ _ _ _ _ _ (hi.trans_le hnM),
      flowEnergy_succ _ _ _ _ _ _ (hi.trans_le hnM)]

/-- The flow on the smaller torus, read on the matched sides, has the
same block step as the larger torus. -/
theorem prime_flow_chain {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) {M k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnM : n ≤ M)
    (hD : FlowInDomain D.b D.Q (M - 1) (T.lam (M - 1)) g)
    (hM : ∀ i, k ≤ i → i < n → Measurable (primeEnergy T M i)) :
    IsChain D.b D.Q M k n (primeEnergy T M) := by
  have hd (i : ℕ) (hki : k ≤ i) (hi : i ≤ n) : HasGibbsDensity (primeEnergy T M i) := by
    have hi₀ := hk.trans hki
    rw [primeEnergy, dite_eq_left hi₀]
    exact transport_density _ _ (hD.1 (i - 1) (by omega))
  refine ⟨hkn, hnM, hd, ?_, ?_⟩
  · intro i hki hi
    apply density_stepDomain
    · exact transport_density (levelSide_succ D.Q D.b M i (hi.trans_le hnM)) _ (hd i hki hi.le)
    · exact (transportEnergy_iff (levelSide_succ D.Q D.b M i (hi.trans_le hnM))
        (fun N H => Measurable H) _).mp (hM i hki hi)
  · intro i hki hi
    refine ⟨0, fun φ => ?_⟩
    rw [add_zero, toStep, Phi44.Proofs.qdiff_prime_step T (hk.trans hki) (hi.trans_le hnM)]
    rfl

private theorem transport_site_exponential {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H : TorusField N → ℝ)
    (a : ℝ) (B : ℝ≥0∞)
    (h : ∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (a * |φ x|)) ∂gibbsLaw H) ≤ B) :
    ∀ x : TorusSite N',
      (∫⁻ φ, ENNReal.ofReal (Real.exp (a * |φ x|)) ∂gibbsLaw (transportEnergy e H)) ≤ B := by
  subst N'
  exact h

/-- S3 gives a common bound for the exponential moment premise (H2). -/
theorem tuned_chains_exponential {K : ℝ} (hK : 0 < K) :
    ∃ B > (0 : ℝ), ∀ (D : TunedSetup) (g : ℝ) (T : TunedFlow D g) (M n : ℕ), n ≤ M →
    (∀ j ≤ M, IsProbabilityMeasure (T.law M j)) →
    (∀ j ≤ M - 1, IsProbabilityMeasure (T.law (M - 1) j)) →
    SubGaussianMoments D.b D.Q M K (T.lam M) g M →
    SubGaussianMoments D.b D.Q (M - 1) K (T.lam (M - 1)) g (M - 1) →
    ∀ i, 1 ≤ i → i ≤ n → ∀ x : TorusSite (D.levSide M i),
      (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂T.law M i) +
        ∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂gibbsLaw (primeEnergy T M i) ≤ ENNReal.ofReal B := by
  let B := 2 * Real.exp ((8 : ℝ) ^ 2 * K ^ 2 * Real.exp 1)
  have hB₀ : 0 < B := by unfold B; positivity
  refine ⟨B + B, add_pos hB₀ hB₀, fun D g T M n hnM hAprob hBprob hA hB i hi hi' x => ?_⟩
  have hmoment {L : ℕ} (hprob : ∀ j ≤ L, IsProbabilityMeasure (T.law L j))
      (hmom : SubGaussianMoments D.b D.Q L K (T.lam L) g L) (j : ℕ) (hj : j ≤ L)
      (x : TorusSite (D.levSide L j)) :
      (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂T.law L j) ≤ ENNReal.ofReal B := by
    let : IsProbabilityMeasure (levelLaw D.b D.Q L (T.lam L) g j) := hprob j hj
    obtain ⟨⟨hint, hbound⟩, _⟩ := metric_level_exponential_moments hK hmom j hj x 8
    change (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂levelLaw D.b D.Q L (T.lam L) g j) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_add hB₀.le hB₀.le]
  apply add_le_add (hmoment hAprob hA i (hi'.trans hnM) x)
  rw [primeEnergy, dite_eq_left hi]
  exact transport_site_exponential (prime_side_eq D.Q D.b M i hi) _ 8 _
    (hmoment hBprob hB (i - 1) (by omega)) x

end Phi44.Proofs.Cum
