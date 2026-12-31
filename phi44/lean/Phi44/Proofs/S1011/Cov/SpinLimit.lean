module

public import Phi44.Statements.S9.TunedTori
public import Phi44.Proofs.S1011.Cov.SpinFourier
public import Phi44.Proofs.S1011.Cov.WeakFourier
public import Phi44.Defs.S1011.Spectral

/-! Spectral measures of the spins on the tuned tori and their Fourier coefficients (paper line 3083). -/

namespace Phi44.Proofs

open Complex Filter MeasureTheory UnitAddTorus Set
open scoped Topology ENNReal

/-- The quotient map from paper momenta to the unit-period torus. -/
@[expose] public noncomputable def covariance_momentumQuotient (p : Fin 4 → ℝ) : UnitAddTorus (Fin 4) :=
  fun i => ((p i / (2 * Real.pi) : ℝ) : UnitAddCircle)

private theorem measurable_momentumQuotient : Measurable covariance_momentumQuotient := by
  apply Measurable.of_eval
  intro i
  exact AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)

private theorem fourier_momentumQuotient (z : Site) (p : Fin 4 → ℝ) :
    mFourier z (covariance_momentumQuotient p) = exp ((momentumDot p z : ℂ) * I) := by
  simp only [mFourier, ContinuousMap.coe_mk, covariance_momentumQuotient, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  unfold momentumDot
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem fourier_grid_phase {N : ℕ} [NeZero N] (j : TorusSite N) (z : Site) :
    mFourier z (covariance_momentumQuotient (torusMomentum j)) =
      exp (wavePhase j (fun i => (z i : ZMod N)) * I) := by
  rw [fourier_momentumQuotient]
  let r : TorusSite N := fun i => (z i : ZMod N)
  have he (i : Fin 4) : (z i : ℝ) = (r i).val + (N : ℝ) * ((z i / (N : ℤ) : ℤ) : ℝ) := by
    have hz := Int.emod_add_mul_ediv (z i) (N : ℤ)
    rw [← ZMod.val_intCast] at hz
    exact_mod_cast hz.symm
  have hc : momentumDot (torusMomentum j) z =
      wavePhase j r + 2 * Real.pi * (∑ i, ((j i).val : ℤ) * (z i / (N : ℤ))) := by
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    unfold momentumDot torusMomentum wavePhase
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [he i]
    field_simp
  rw [hc]
  push_cast
  rw [add_mul, exp_add]
  have hp (k : ℤ) : exp ((2 * (Real.pi : ℂ) * k) * I) = 1 := by
    rw [show (2 * (Real.pi : ℂ) * k) * I = k * (2 * (Real.pi : ℂ) * I) by ring,
      exp_int_mul, exp_two_pi_mul_I, one_zpow]
  have hh : (∑ i, ((j i).val : ℂ) * (↑(z i / (N : ℤ)) : ℂ)) =
      (↑(∑ i, ((j i).val : ℤ) * (z i / (N : ℤ))) : ℂ) := by push_cast; rfl
  rw [hh, hp, mul_one]

/-- The measure whose atoms are the normalized discrete wave variances. -/
public noncomputable def covariance_spinSpectrum (N : ℕ) [NeZero N] (mass g : ℝ) :
    FiniteMeasure (UnitAddTorus (Fin 4)) :=
  ⟨∑ j : TorusSite N, ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 *
    (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g)) •
      Measure.dirac (covariance_momentumQuotient (torusMomentum j)),
    ⟨by
      simp only [Measure.finsetSum_apply _ _ Set.univ, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩⟩

/-- The integral of a real test with respect to the atomic spin spectrum. -/
public theorem covariance_spinSpectrum_integral {N : ℕ} [NeZero N]
    (mass g : ℝ) (F : UnitAddTorus (Fin 4) → ℝ) :
    ∫ p, F p ∂(covariance_spinSpectrum N mass g : Measure _) =
      (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
        F (covariance_momentumQuotient (torusMomentum j)) *
          (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g) := by
  classical
  change (∫ p, F p ∂(∑ j : TorusSite N, ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 *
    (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g)) •
      Measure.dirac (covariance_momentumQuotient (torusMomentum j)))) = _
  rw [integral_finsetSum_measure, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have hn : 0 ≤ (N : ℝ)⁻¹ ^ 4 * (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hn, smul_eq_mul]
    ring
  · intro j _
    exact (integrable_dirac (a := covariance_momentumQuotient (torusMomentum j)) (by simp)).smul_measure
      ENNReal.ofReal_ne_top

/-- The coefficient of the grid measure is the corresponding spin correlation on the torus. -/
public theorem covariance_spinSpectrum_coefficient (hf : TorusFourier.Stmt) {N : ℕ} [NeZero N]
    (mass g : ℝ) (hI : ∀ x y : TorusSite N,
      Integrable (fun φ => φ x * φ y) (torusGibbs N mass g)) (z : Site) :
    ∫ p, mFourier z p ∂(covariance_spinSpectrum N mass g : Measure _) =
      ((∫ φ, φ (fun i => (z i : ZMod N)) * φ 0 ∂torusGibbs N mass g : ℝ) : ℂ) := by
  classical
  change (∫ p, mFourier z p ∂(∑ j : TorusSite N, ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 *
    (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g)) •
      Measure.dirac (covariance_momentumQuotient (torusMomentum j)))) = _
  rw [integral_finsetSum_measure]
  · have hn (j : TorusSite N) : 0 ≤ (N : ℝ)⁻¹ ^ 4 *
        (∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs N mass g) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    simp only [integral_smul_measure, integral_dirac, fourier_grid_phase,
      Complex.real_smul]
    symm
    rw [covariance_spin_fourier_inversion hf mass g hI (fun i => (z i : ZMod N)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← inv_pow, ENNReal.toReal_ofReal (hn j), ofReal_mul, ofReal_pow, ofReal_inv, ofReal_natCast, mul_assoc]
  · intro j _
    exact (integrable_dirac (a := covariance_momentumQuotient (torusMomentum j)) (by simp)).smul_measure
      ENNReal.ofReal_ne_top

/-- The finite measure with density `Ĝ(p) (2π)⁻⁴`, folded from the Brillouin zone. -/
@[expose] public noncomputable def covariance_criticalSpectrum (Ghat : (Fin 4 → ℝ) → ℝ)
    (hI : IntegrableOn Ghat brillouinZone) : FiniteMeasure (UnitAddTorus (Fin 4)) := by
  let c : ℝ := (2 * Real.pi)⁻¹ ^ 4
  let μ := (volume.restrict brillouinZone).withDensity fun p => ENNReal.ofReal (c * Ghat p)
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (hI.const_mul c).hasFiniteIntegral
  exact ⟨μ.map covariance_momentumQuotient, inferInstance⟩

/-- The Fourier coefficients of the limiting measure are the critical two-point function. -/
public theorem covariance_criticalSpectrum_coefficient {g : ℝ} {Ghat : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g Ghat) (hn : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ Ghat p)
    (z : Site) :
    ∫ p, mFourier z p ∂(covariance_criticalSpectrum Ghat hG.1 : Measure _) =
      (twoPoint g z : ℂ) := by
  let c : ℝ := (2 * Real.pi)⁻¹ ^ 4
  change (∫ p, mFourier z p ∂(((volume.restrict brillouinZone).withDensity
    fun p => ENNReal.ofReal (c * Ghat p)).map covariance_momentumQuotient)) = _
  rw [integral_map measurable_momentumQuotient.aemeasurable (mFourier z).continuous.aestronglyMeasurable]
  have hmeas : AEMeasurable (fun p => ENNReal.ofReal (c * Ghat p)) (volume.restrict brillouinZone) :=
    (hG.1.const_mul c).aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : ∫ p in brillouinZone, (ENNReal.ofReal (c * Ghat p)).toReal •
      mFourier z (covariance_momentumQuotient p) =
      ∫ p in brillouinZone, (c : ℂ) * (exp (I * (momentumDot p z : ℂ)) * (Ghat p : ℂ)) := by
    apply integral_congr_ae
    filter_upwards [hn] with p hp
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hp), fourier_momentumQuotient,
      Complex.real_smul, ofReal_mul, mul_comm (I : ℂ)]
    ring
  rw [he, integral_const_mul]
  exact (hG.2.2 z).symm

private theorem twoPoint_test_tendsto {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (z : Site) :
    Tendsto (fun n => ∫ φ, φ z * φ 0 ∂μ n) atTop (𝓝 (∫ φ, φ z * φ 0 ∂ν)) := by
  classical
  let s : Finset Site := {z, 0}
  let x : s := ⟨z, by simp [s]⟩
  let y : s := ⟨0, by simp [s]⟩
  let F (φ : s → ℝ) := φ x * φ y
  have hc : Continuous F := (continuous_apply x).mul (continuous_apply y)
  have hp : PolyBounded F := by
    refine ⟨1, 2, fun φ => ?_⟩
    change |φ x * φ y| ≤ _
    rw [abs_mul, one_mul, sq]
    have hl (a : s) : |φ a| ≤ 1 + ∑ i, |φ i| :=
      (Finset.single_le_sum (f := fun i => |φ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (hl x) (hl y) (abs_nonneg _) ((abs_nonneg _).trans (hl x))
  exact (h s F hc hp).2.2

/-- Weak convergence of the spin spectrum at fixed coupling along the tuned depths.
The local second moments give the Fourier coefficients of the limit. -/
public theorem covariance_tuned_spectrum_tendsto (hf : TorusFourier.Stmt)
    {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (ht : ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g))
    (hI : ∀ᶠ M in atTop, ∀ x y : TorusSite (D.side M),
      Integrable (fun φ => φ x * φ y) (T.gibbs M))
    {Ghat : (Fin 4 → ℝ) → ℝ} (hG : IsCriticalSpectralDensity g Ghat)
    (hn : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ Ghat p) :
    Tendsto (fun M => covariance_spinSpectrum (D.side M) (T.lam M) g) atTop
      (𝓝 (covariance_criticalSpectrum Ghat hG.1)) := by
  apply covariance_tendsto_of_fourier
  intro z
  rw [covariance_criticalSpectrum_coefficient hG hn]
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp (twoPoint_test_tendsto ht z)
  have he : ∀ᶠ M in atTop, (∫ p, mFourier z p ∂(covariance_spinSpectrum (D.side M) (T.lam M) g : Measure _)) =
      (((∫ φ, φ z * φ 0 ∂torusLaw (D.side M) (T.gibbs M)) : ℝ) : ℂ) := by
    filter_upwards [hI] with M hM
    rw [covariance_spinSpectrum_coefficient hf _ _ hM]
    congr 1
    unfold torusLaw
    have hm : Measurable (periodize (D.side M)) := by
      exact Measurable.of_eval fun x => measurable_pi_apply _
    have hmeas : Measurable (fun φ : Field => φ z * φ 0) :=
      (measurable_pi_apply z).mul (measurable_pi_apply 0)
    rw [integral_map hm.aemeasurable hmeas.aestronglyMeasurable]
    have hz : (fun i : Fin 4 => ((0 : Site) i : ZMod (D.side M))) = 0 := by
      funext i
      simp only [Pi.zero_apply, Int.cast_zero]
    simp only [periodize, hz, TunedFlow.gibbs]
  have hcrit : (∫ φ, φ z * φ 0 ∂criticalLaw g) = twoPoint g z := by
    simp only [twoPoint, mul_comm]
  rw [hcrit] at hlim
  exact hlim.congr' (he.mono fun _ hM => hM.symm)

end Phi44.Proofs
