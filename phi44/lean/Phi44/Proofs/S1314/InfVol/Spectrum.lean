module

public import Phi44.Proofs.S1314.InfVol.Momentum
public import Phi44.Proofs.S1314.InfVol.Exports
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.S1011.Cov.SpectralUniqueness
import Phi44.Proofs.S1011.Cov.TorusComparison
import Phi44.Proofs.S1011.Cov.TorusDensity
import Phi44.Proofs.S1011.Cov.BrillouinMeasure
import Phi44.Proofs.S9.DataProb
import Phi44.Proofs.S9.TwoMasses.Susceptibility
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-!
# Identification of the limiting symbol

Instead of excluding the origin and testing the reciprocal, multiply the
finite torus spectrum by the continuous limiting symbol. Uniform convergence
of the inverse variances then gives convergence to Haar measure.
-/

public section

open MeasureTheory Filter Set UnitAddTorus
open scoped ENNReal Topology

namespace Phi44.Proofs.InfVol

private abbrev MomentumTorus := UnitAddTorus (Fin 4)

private theorem continuous_test_limit {ν : ℕ → FiniteMeasure MomentumTorus}
    {σ : FiniteMeasure MomentumTorus} (h : Tendsto ν atTop (𝓝 σ)) (F : C(MomentumTorus, ℝ)) :
    Tendsto (fun n => ∫ q, F q ∂(ν n : Measure MomentumTorus)) atTop
      (𝓝 (∫ q, F q ∂(σ : Measure MomentumTorus))) :=
  (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (ofCompactSupport F F.continuous
      (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)))

private theorem centered_grid_volume (F : C(MomentumTorus, ℝ))
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] (hL : Tendsto L atTop atTop) (hEven : ∀ M, Even (L M)) :
    Tendsto (fun M => (L M : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (L M),
      F (covariance_momentumQuotient (torusMomentum j))) atTop (𝓝 (∫ q, F q)) := by
  have hh := critical_centeredGrid_limit riemannSumOfCellOscillation
    (F.continuous.comp continuous_momentumQuotient).continuousOn hL hEven
  have hi := integral_map (μ := volume.restrict brillouinZone)
    continuous_momentumQuotient.measurable.aemeasurable F.continuous.aestronglyMeasurable
  rw [covariance_brillouin_quotient_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at hi
  have he : (2 * Real.pi)⁻¹ ^ 4 * ∫ q in brillouinZone, F (covariance_momentumQuotient q) = ∫ q, F q := by
    rw [← hi, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ Real.two_pi_pos.ne', one_pow, one_mul]
  simp only [Function.comp_apply, he] at hh
  simpa only [quotient_centeredMomentum] using hh

private theorem latticeSymbol_pos_ae : ∀ᵐ p ∂volume.restrict brillouinZone, 0 < latticeSymbol p := by
  have hs : ∀ᵐ p ∂volume.restrict brillouinZone, p ∈ brillouinZone := ae_restrict_mem measurableSet_Icc
  have h0 : ∀ᵐ p ∂volume.restrict brillouinZone, p ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hs, h0] with p hp hp0
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hp0
  have h₁ : -(2 * Real.pi) < p k := by linarith only [hp.1 k, Real.pi_pos]
  have h₂ : p k < 2 * Real.pi := by linarith only [hp.2 k, Real.pi_pos]
  have hc : 0 < 1 - Real.cos (p k) := sub_pos.mpr <|
    (Real.cos_le_one _).lt_of_ne (fun he => hk ((Real.cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp he))
  apply mul_pos two_pos
  exact hc.trans_le (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (Real.cos_le_one (p i))) (Finset.mem_univ k))

private theorem density_product_eq_one {F : C(MomentumTorus, ℝ)} {H : MomentumTorus → ℝ}
    (hH : Measurable H) (hi : Integrable H) (h₀ : ∀ᵐ q, 0 ≤ F q * H q)
    (h : ∀ f : C(MomentumTorus, ℝ), (∫ q, f q * (F q * H q)) = ∫ q, f q) :
    ∀ᵐ q, F q * H q = 1 := by
  let G (q : MomentumTorus) := F q * H q
  have hG : Measurable G := F.continuous.measurable.mul hH
  have hGi : Integrable G := hi.bdd_mul F.continuous.aestronglyMeasurable
    (Eventually.of_forall fun q => F.norm_coe_le_norm q)
  let μ : Measure MomentumTorus := volume.withDensity fun q => ENNReal.ofReal (G q)
  let instInfVolFiniteMeasure : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hGi.hasFiniteIntegral
  have hμ : (⟨μ, inferInstance⟩ : FiniteMeasure MomentumTorus) = ⟨volume, inferInstance⟩ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change (∫ q, f q ∂μ) = ∫ q, f q
    rw [integral_withDensity_eq_integral_toReal_smul (hG.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (integral_congr_ae (h₀.mono fun q hq => ?_)).trans (h f.toContinuousMap)
    rw [ENNReal.toReal_ofReal hq, smul_eq_mul, mul_comm]
    rfl
  have he : μ = (volume : Measure MomentumTorus).withDensity 1 := by
    rw [withDensity_one]
    exact congrArg (fun m : FiniteMeasure MomentumTorus => m.val) hμ
  have hae := (withDensity_eq_iff_of_sigmaFinite hG.aemeasurable.ennreal_ofReal aemeasurable_const).mp he
  filter_upwards [hae, h₀] with q hq hq₀
  have hh : (ENNReal.ofReal (F q * H q)).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hq
  simpa only [ENNReal.toReal_ofReal hq₀, ENNReal.toReal_one] using hh

/-- Identify the limit with the reciprocal density by multiplying the spin
spectrum by the limiting symbol before passing to the limit. -/
theorem identify_spectrum {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hg : 0 < g) (hL : Tendsto D.side atTop atTop) (hEven : Even D.Q)
    (hResp : ResponseFamily.ExistsUnique.Stmt)
    (ht : ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g))
    (f : (Fin 4 → ℝ) → ℝ) (hf : Continuous f) (hf₀ : ∀ p, 0 ≤ f p)
    (hper : ∀ p (n : Site), f (fun k => p k + (2 * Real.pi) * n k) = f p)
    (hunif : ∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ j : TorusSite (D.side M),
      dist (wavePrecision T M j) (f (torusMomentumBZ j)) < ε)
    {Ghat : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g Ghat) {c : ℝ} (hc : 0 < c)
    (hGb : ∀ᵐ p : Fin 4 → ℝ, c / latticeSymbol p ≤ Ghat p) :
    ∀ᵐ p ∂volume.restrict brillouinZone, 0 < Ghat p ∧ f p = (Ghat p)⁻¹ := by
  obtain ⟨F, hF⟩ := exists_continuous_momentum_lift hf hper
  obtain ⟨H, hHm, hHi, hHe⟩ := covariance_exists_torus_density hG.1
  have hGpos : ∀ᵐ p ∂volume.restrict brillouinZone, 0 < Ghat p := by
    filter_upwards [hGb.filter_mono (ae_mono Measure.restrict_le_self), latticeSymbol_pos_ae] with p h₁ h₂
    exact (div_pos hc h₂).trans_le h₁
  let ν M := covariance_spinSpectrum (D.side M) (T.lam M) g
  let σ := covariance_criticalSpectrum Ghat hG.1
  have hν : Tendsto ν atTop (𝓝 σ) := covariance_tuned_spectrum_tendsto
    Phi44.Proofs.torusFourier T ht (Eventually.of_forall fun M =>
      twoMasses_spinPair_integrable dataGibbsIsProbability hg (T.lam M)) hG (hGpos.mono fun _ h => h.le)
  let v (M : ℕ) (j : TorusSite (D.side M)) := ∫ φ, ‖wave j φ‖ ^ 2 ∂T.gibbs M
  have hv (M : ℕ) (j : TorusSite (D.side M)) : 0 < v M j := by
    obtain ⟨hLp, hpos, _⟩ := hResp (D.side M) (T.lam M) g hg j
    change 0 < ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs (D.side M) (T.lam M) g
    rw [← covariance_wave_sqNorm_toReal hLp]
    exact ENNReal.toReal_pos hpos.ne' (TwoGrad.scalar_sqNorm_ne_top hLp)
  have he (M : ℕ) (j : TorusSite (D.side M)) : wavePrecision T M j * v M j = 1 := by
    have hLp := (hResp (D.side M) (T.lam M) g hg j).1
    change ((sqNorm (torusGibbs (D.side M) (T.lam M) g) (wave j)).toReal)⁻¹ * v M j = 1
    rw [covariance_wave_sqNorm_toReal hLp]
    exact inv_mul_cancel₀ (hv M j).ne'
  let mass (M : ℕ) := (D.side M : ℝ)⁻¹ ^ 4 * ∑ j, v M j
  let B := (∫ q, (1 : ℝ) ∂(σ : Measure MomentumTorus)) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (integral_nonneg fun _ => zero_le_one) zero_lt_one
  have hm : ∀ᶠ M in atTop, mass M ≤ B := by
    have hl := continuous_test_limit hν (1 : C(MomentumTorus, ℝ))
    dsimp only [ν, ContinuousMap.one_apply] at hl
    simp only [covariance_spinSpectrum_integral, one_mul] at hl
    exact hl.eventually_le_const (lt_add_one _)
  have htest (ψ : C(MomentumTorus, ℝ)) : (∫ q, ψ q * (F q * H q)) = ∫ q, ψ q := by
    let ψF := ψ * F
    have hleft := continuous_test_limit hν ψF
    rw [covariance_criticalSpectrum_integral hG.1 (hGpos.mono fun _ h => h.le) hHm hHe] at hleft
    have hright := centered_grid_volume ψ hL (fun M => hEven.mul_right _)
    have hdiff : Tendsto (fun M => (∫ q, ψF q ∂(ν M : Measure MomentumTorus)) -
        (D.side M : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (D.side M), ψ (covariance_momentumQuotient (torusMomentum j)))
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      let δ := ε / (2 * (‖ψ‖ + 1) * B)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      filter_upwards [hm, hunif δ hδ] with M hM huni
      let q (j : TorusSite (D.side M)) := covariance_momentumQuotient (torusMomentum j)
      let a := (D.side M : ℝ)⁻¹ ^ 4
      have ha : 0 ≤ a := by dsimp [a]; positivity
      change dist ((∫ q, ψF q ∂(ν M : Measure MomentumTorus)) - a * ∑ j, ψ (q j)) 0 < ε
      rw [Real.dist_eq, sub_zero, covariance_spinSpectrum_integral, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_nonneg ha]
      have hpt (j : TorusSite (D.side M)) :
          |ψF (q j) * v M j - ψ (q j)| ≤ ((‖ψ‖ + 1) * δ) * v M j := by
        have hclose : |F (q j) - wavePrecision T M j| ≤ δ := by
          rw [show F (q j) = f (torusMomentumBZ j) by
            rw [← hF, quotient_torusMomentumBZ], abs_sub_comm]
          exact (huni j).le
        change |ψ (q j) * F (q j) * v M j - ψ (q j)| ≤ _
        have hψ : wavePrecision T M j * v M j * ψ (q j) = ψ (q j) := by
          rw [he M j, one_mul]
        rw [show ψ (q j) * F (q j) * v M j - ψ (q j) =
          ψ (q j) * (F (q j) - wavePrecision T M j) * v M j by
          linear_combination hψ]
        rw [abs_mul, abs_mul, abs_of_pos (hv M j)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ((ψ.norm_coe_le_norm (q j)).trans (le_add_of_nonneg_right zero_le_one))
            hclose (abs_nonneg _) (by positivity)) (hv M j).le
      calc
        _ ≤ a * ∑ j, (((‖ψ‖ + 1) * δ) * v M j) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpt j)) ha
        _ = ((‖ψ‖ + 1) * δ) * mass M := by rw [← Finset.mul_sum]; unfold mass; ring
        _ ≤ ((‖ψ‖ + 1) * δ) * B := mul_le_mul_of_nonneg_left hM (by positivity)
        _ < ε := by
          have hp : ‖ψ‖ + 1 ≠ 0 := by positivity
          dsimp [δ]
          field_simp [hB.ne', hp]
          nlinarith only [hB, hε, norm_nonneg ψ, mul_pos hB (show 0 < ‖ψ‖ + 1 by positivity)]
    have hz := tendsto_nhds_unique (hleft.sub hright) hdiff
    simpa only [ψF, ContinuousMap.mul_apply, mul_assoc] using sub_eq_zero.mp hz
  have hnonneg : ∀ᵐ q, 0 ≤ F q * H q := by
    apply (covariance_ae_quotient_iff (measurableSet_le measurable_const (F.continuous.measurable.mul hHm))).mpr
    filter_upwards [hHe, hGpos] with p hp hgp
    rw [Pi.mul_apply, hF, hp]
    exact mul_nonneg (hf₀ p) hgp.le
  have hprod := (covariance_ae_quotient_iff
    (measurableSet_eq_fun (F.continuous.measurable.mul hHm) measurable_const)).mp
      (density_product_eq_one hHm hHi hnonneg htest)
  filter_upwards [hprod, hHe, hGpos] with p hp he' hpos
  rw [Pi.mul_apply, hF, he'] at hp
  exact ⟨hpos, eq_inv_of_mul_eq_one_left hp⟩

end Phi44.Proofs.InfVol
