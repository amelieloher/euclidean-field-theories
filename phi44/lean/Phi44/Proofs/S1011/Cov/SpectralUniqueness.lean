module

public import Phi44.Defs.S1011.Spectral
import Phi44.Proofs.S1011.Cov.TorusDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Any integrable version of the critical spectral density has the same
values almost everywhere, as used in Theorem 10.1. -/

namespace Phi44.Proofs

open Filter MeasureTheory UnitAddTorus Complex
open scoped ENNReal Topology

private abbrev MomentumTorus := UnitAddTorus (Fin 4)

private theorem character_quotient (z : Site) (p : Fin 4 → ℝ) :
    mFourier z (covariance_momentumQuotient p) = exp (I * (momentumDot p z : ℂ)) := by
  rw [mul_comm I]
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

private theorem density_fourier {g : ℝ} {G : (Fin 4 → ℝ) → ℝ} {H : MomentumTorus → ℝ}
    (hG : IsCriticalSpectralDensity g G) (hH : Measurable H)
    (he : ∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = G p) (z : Site) :
    ∫ t : MomentumTorus, (H t : ℂ) • mFourier z t = (twoPoint g z : ℂ) := by
  let c : ℝ := (2 * Real.pi) ^ 4
  have hc : 0 < c := by dsimp only [c]; positivity
  let f (t : MomentumTorus) : ℂ := (H t : ℂ) • mFourier z t
  have hf : Measurable f := (continuous_ofReal.measurable.comp hH).smul (mFourier z).continuous.measurable
  have hq : Measurable covariance_momentumQuotient := by
    exact Measurable.of_eval fun i => AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)
  have heq : ∫ p in brillouinZone, f (covariance_momentumQuotient p) =
      ∫ p in brillouinZone, exp (I * (momentumDot p z : ℂ)) * (G p : ℂ) := by
    apply integral_congr_ae
    filter_upwards [he] with p hp
    simp only [f, hp, character_quotient, smul_eq_mul, mul_comm]
  have hmap := integral_map (μ := volume.restrict brillouinZone) hq.aemeasurable hf.aestronglyMeasurable
  rw [covariance_brillouin_quotient_map, integral_smul_measure, ENNReal.toReal_ofReal hc.le, heq] at hmap
  have hg := hG.2.2 z
  rw [← hmap, real_smul, ← mul_assoc, ← ofReal_mul] at hg
  have hcc : (2 * Real.pi)⁻¹ ^ 4 * c = 1 := by
    dsimp only [c]
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  simpa only [hcc, ofReal_one, one_mul] using hg.symm

private theorem same_density_of_coefficients {H J : MomentumTorus → ℝ}
    (hHm : Measurable H) (hJm : Measurable J) (hH : Integrable H) (hJ : Integrable J)
    (h : ∀ z : Site, (∫ t, (H t : ℂ) • mFourier z t) = ∫ t, (J t : ℂ) • mFourier z t) :
    H =ᵐ[volume] J := by
  let F (t : MomentumTorus) := H t - J t
  let P (t : MomentumTorus) := max (F t) 0
  let N (t : MomentumTorus) := max (-F t) 0
  have hF : Integrable F := hH.sub hJ
  have hP : Integrable P := hF.pos_part
  have hN : Integrable N := hF.neg.pos_part
  have hPm : Measurable P := (hHm.sub hJm).max measurable_const
  have hNm : Measurable N := (hHm.sub hJm).neg.max measurable_const
  let μ : FiniteMeasure MomentumTorus := ⟨volume.withDensity (fun t => ENNReal.ofReal (P t)),
    isFiniteMeasure_withDensity_ofReal hP.hasFiniteIntegral⟩
  let ν : FiniteMeasure MomentumTorus := ⟨volume.withDensity (fun t => ENNReal.ofReal (N t)),
    isFiniteMeasure_withDensity_ofReal hN.hasFiniteIntegral⟩
  have hφ (z : Site) (f : MomentumTorus → ℝ) (hf : Integrable f) :
      Integrable (fun t => (f t : ℂ) • mFourier z t) := by
    have hfc : Integrable (fun t => (f t : ℂ)) := hf.ofReal
    exact hfc.smul_bdd (𝕜 := ℂ) ‖mFourier z‖ (mFourier z).continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => (mFourier z).norm_coe_le_norm t)
  have hPt (t : MomentumTorus) : (ENNReal.ofReal (P t)).toReal = P t :=
    ENNReal.toReal_ofReal (le_max_right _ _)
  have hNt (t : MomentumTorus) : (ENNReal.ofReal (N t)).toReal = N t :=
    ENNReal.toReal_ofReal (le_max_right _ _)
  have hcoeff (z : Site) :
      (∫ t, mFourier z t ∂(μ : Measure _)) = ∫ t, mFourier z t ∂(ν : Measure _) := by
    change (∫ t, mFourier z t ∂volume.withDensity (fun t => ENNReal.ofReal (P t))) =
      ∫ t, mFourier z t ∂volume.withDensity (fun t => ENNReal.ofReal (N t))
    rw [integral_withDensity_eq_integral_toReal_smul₀ hPm.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hNm.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [hPt, hNt, real_smul]
    change (∫ t, (P t : ℂ) • mFourier z t) = ∫ t, (N t : ℂ) • mFourier z t
    apply sub_eq_zero.mp
    rw [← integral_sub (hφ z P hP) (hφ z N hN)]
    have he (t : MomentumTorus) : (P t : ℂ) • mFourier z t - (N t : ℂ) • mFourier z t =
        (H t : ℂ) • mFourier z t - (J t : ℂ) • mFourier z t := by
      rw [← sub_smul, ← sub_smul, ← ofReal_sub, ← ofReal_sub]
      congr 2
      exact max_zero_sub_max_neg_zero_eq_self _
    simp_rw [he]
    rw [integral_sub (hφ z H hH) (hφ z J hJ), h z, sub_self]
  have hlim := covariance_tendsto_of_fourier (μ := fun _ => μ) (ν := ν) (fun z => by
    rw [← hcoeff z]
    exact tendsto_const_nhds)
  have hμν : (μ : Measure MomentumTorus) = (ν : Measure MomentumTorus) :=
    congrArg (fun m : FiniteMeasure MomentumTorus => (m : Measure MomentumTorus))
      (tendsto_nhds_unique tendsto_const_nhds hlim)
  have he := (withDensity_eq_iff_of_sigmaFinite hPm.aemeasurable.ennreal_ofReal
    hNm.aemeasurable.ennreal_ofReal).mp hμν
  filter_upwards [he] with t ht
  have hh := congrArg ENNReal.toReal ht
  change (ENNReal.ofReal (P t)).toReal = (ENNReal.ofReal (N t)).toReal at hh
  rw [hPt, hNt] at hh
  apply sub_eq_zero.mp
  exact (max_zero_sub_max_neg_zero_eq_self (F t)).symm.trans (sub_eq_zero.mpr hh)

/-- Integrable versions with the same lattice Fourier coefficients agree
almost everywhere in the Brillouin zone. -/
public theorem covariance_spectral_ae_eq {g : ℝ} {G J : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (hJ : IsCriticalSpectralDensity g J) :
    G =ᵐ[volume.restrict brillouinZone] J := by
  obtain ⟨H, hHm, hHi, hHe⟩ := covariance_exists_torus_density hG.1
  obtain ⟨K, hKm, hKi, hKe⟩ := covariance_exists_torus_density hJ.1
  have hHK := same_density_of_coefficients hHm hKm hHi hKi fun z =>
    (density_fourier hG hHm hHe z).trans (density_fourier hJ hKm hKe z).symm
  have hpull : ∀ᵐ p ∂volume.restrict brillouinZone,
      H (covariance_momentumQuotient p) = K (covariance_momentumQuotient p) :=
    (covariance_ae_quotient_iff (measurableSet_eq_fun hHm hKm)).mp hHK
  filter_upwards [hHe, hKe, hpull] with p ha hb hc
  exact ha.symm.trans (hc.trans hb)

end Phi44.Proofs
