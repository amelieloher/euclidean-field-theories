module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Tilted

/-! # Integrability of the reference spin in the Griffiths–Simon limit -/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPS.Block

private noncomputable def exponent (g lam s : ℝ) : ℝ :=
  -(g / 4) * s ^ 4 - ((8 + lam) / 2) * s ^ 2

private theorem integrable_weighted_power (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    Integrable (fun s => Real.exp (exponent g lam s) * s ^ p) := by
  let d := (8 + lam) / 2
  let C := (1 - d) ^ 2 / g
  have hG : Integrable (fun s : ℝ => |s| ^ p * Real.exp ((-1 : ℝ) * s ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (p : ℝ))
      (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg p))
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)] using h.norm
  refine (hG.const_mul (Real.exp C)).mono' ?_ (Eventually.of_forall fun s => ?_)
  · unfold exponent
    fun_prop
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc
      _ = |s| ^ p * Real.exp (exponent g lam s) := mul_comm _ _
      _ ≤ |s| ^ p * Real.exp (C + (-1 : ℝ) * s ^ 2) := by
        gcongr
        unfold exponent
        change -(g / 4) * s ^ 4 - d * s ^ 2 ≤ C + (-1 : ℝ) * s ^ 2
        have hC : g * C = (1 - d) ^ 2 := by
          dsimp [C]
          field_simp
        rw [← sub_nonpos]
        apply nonpos_of_mul_nonpos_left _ hg
        rw [mul_comm _ g, mul_sub, mul_add, hC]
        nlinarith only [sq_nonneg (g * s ^ 2 / 2 - (1 - d))]
      _ = _ := by rw [Real.exp_add]; ring

public theorem integrable_single_density (g lam : ℝ) (hg : 0 < g) :
    Integrable (fun s : ℝ => Real.exp (-(g / 4) * s ^ 4 - ((8 + lam) / 2) * s ^ 2)) := by
  simpa only [exponent, pow_zero, mul_one] using integrable_weighted_power g lam hg 0

private theorem singleLaw_tilted (g lam : ℝ) (hg : 0 < g) :
    Phi44.GPPS.singleLaw g lam = volume.tilted (exponent g lam) := by
  have hmeas : Measurable (exponent g lam) := by
    unfold exponent
    fun_prop
  unfold Phi44.GPPS.singleLaw Phi44.GPPS.singleWeight Measure.tilted
  have hZ := integral_eq_lintegral_of_nonneg_ae (μ := volume)
    (Eventually.of_forall fun s => (Real.exp_pos (exponent g lam s)).le)
    (hmeas.exp.aestronglyMeasurable)
  change _ = volume.withDensity fun s =>
    ENNReal.ofReal (Real.exp (exponent g lam s) / ∫ x, Real.exp (exponent g lam x))
  have hpos : (∫⁻ s, ENNReal.ofReal (Real.exp (exponent g lam s))) ≠ 0 := by
    have hi : Integrable (fun s => Real.exp (exponent g lam s)) := integrable_single_density g lam hg
    intro hz
    have hp := integral_exp_pos hi
    rw [hZ, hz, ENNReal.toReal_zero] at hp
    exact (lt_irrefl 0) hp
  change (∫⁻ s, ENNReal.ofReal (Real.exp (exponent g lam s)))⁻¹ •
    volume.withDensity (fun s => ENNReal.ofReal (Real.exp (exponent g lam s))) = _
  rw [hZ, ← withDensity_smul _ hmeas.exp.ennreal_ofReal]
  congr 1
  funext s
  have hdiv (a : ℝ) (b : ℝ≥0∞) (hb : b ≠ 0) :
      ENNReal.ofReal (a / b.toReal) = b⁻¹ * ENNReal.ofReal a := by
    rw [div_eq_inv_mul, ← ENNReal.toReal_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hb)]
  rw [hdiv _ _ hpos]
  rfl

public theorem singleLaw_integrable (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    IsProbabilityMeasure (Phi44.GPPS.singleLaw g lam) ∧
      Integrable (fun s => s ^ p) (Phi44.GPPS.singleLaw g lam) := by
  have h : Integrable (fun s => Real.exp (exponent g lam s)) := integrable_single_density g lam hg
  rw [singleLaw_tilted g lam hg]
  exact ⟨isProbabilityMeasure_tilted h,
    (integrable_tilted_iff h _).2 (integrable_weighted_power g lam hg p)⟩

public theorem singleMoment_ratio (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    Phi44.GPPS.singleMoment g lam p =
      (∫ z : ℝ, Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2) * z ^ p) /
        ∫ z : ℝ, Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2) := by
  rw [Phi44.GPPS.singleMoment, singleLaw_tilted g lam hg, integral_tilted, div_eq_inv_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [exponent, smul_eq_mul, div_eq_inv_mul, mul_assoc]

end Phi44.Proofs.GPPS.Block
