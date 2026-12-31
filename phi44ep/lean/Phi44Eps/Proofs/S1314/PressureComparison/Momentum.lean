module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The momentum integral of the infrared bound

Paper `paper/phi44eps.tex`, line 4775: `∫ exp(-R² ω(p)^{2/α})/ω(p) dp` over `[-π,π]³` is at most `C R^{α-3}`, for every `R > 0`, with an absolute constant. Here `ω(p)^{2/α} = lapSymbol p ≥ |p|²/4`
on the zone, so the integrand is at most `(2R)^α ψ(Rp)` with the integrable function `ψ(q) = e^{-|q|²/4}(|q|^{-3/2} + |q|^{-2})`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.PressureComparison

private theorem integrable_radial {s : ℝ} (hs : s < 3) : Integrable fun q : Space => ‖q‖ ^ (-s) * Real.exp (-(1 / 4) * ‖q‖ ^ 2) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure Space) (f := fun y : ℝ => y ^ (-s) * Real.exp (-(1 / 4) * y ^ 2))).2
  refine h ((integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (s := 2 - s) (by norm_num) (by linarith)).congr_fun (fun y hy => ?_) measurableSet_Ioi)
  have hy : 0 < y := hy
  have e : y ^ (2 - s) = y ^ 2 * y ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hy]
    norm_num [sub_eq_add_neg]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [e, mul_assoc]

/-- The majorant. -/
private noncomputable def majorant (q : Space) : ℝ := (‖q‖ ^ (-(3 / 2) : ℝ) + ‖q‖ ^ (-2 : ℝ)) * Real.exp (-(1 / 4) * ‖q‖ ^ 2)

private theorem integrable_majorant : Integrable majorant := by
  refine ((integrable_radial (s := 3 / 2) (by norm_num)).add (integrable_radial (s := 2) (by norm_num))).congr (.of_forall fun q => ?_)
  simp only [majorant, Pi.add_apply]
  ring

private theorem majorant_nonneg (q : Space) : 0 ≤ majorant q := by
  unfold majorant
  positivity

private theorem rpow_neg_le {x a : ℝ} (hx : 0 < x) (h1 : 3 / 2 ≤ a) (h2 : a ≤ 2) : x ^ (-a) ≤ x ^ (-(3 / 2) : ℝ) + x ^ (-2 : ℝ) := by
  rcases le_total 1 x with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)).trans (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))

/-- The integral of `exp(-R² ω^{2/α})/ω` over the momenta is at most `C R^{α-3}`. -/
theorem exists_momentum_integral_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ R : ℝ, 0 < R →
    (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, Real.exp (-R ^ 2 * lapSymbol p) * (latticeSymbol ε p)⁻¹ ≤ C * R ^ (alphaExp ε - 3) := by
  set I := ∫ q, majorant q with hI
  have hI0 : 0 ≤ I := integral_nonneg majorant_nonneg
  refine ⟨(2 * Real.pi)⁻¹ ^ 3 * (4 * I), by positivity, fun ε hε R hR => ?_⟩
  have hα1 : 3 / 2 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have hα2 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  have hpt (p : Space) (hp : p ∈ brillouinZone) (hp0 : p ≠ 0) :
      Real.exp (-R ^ 2 * lapSymbol p) * (latticeSymbol ε p)⁻¹ ≤ 4 * R ^ alphaExp ε * majorant (R • p) := by
    have hn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    have h1 : ‖p‖ ^ 2 / 4 ≤ lapSymbol p := by linarith [ResponseWave.norm_sq_le hp]
    have h2 : Real.exp (-R ^ 2 * lapSymbol p) ≤ Real.exp (-(1 / 4) * ‖R • p‖ ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg R)]
    have h3 : (latticeSymbol ε p)⁻¹ ≤ 4 * ‖p‖ ^ (-alphaExp ε) := by
      have h4 : (‖p‖ / 2) ^ alphaExp ε ≤ latticeSymbol ε p := by
        rw [latticeSymbol, show alphaExp ε = 2 * (alphaExp ε / 2) by ring, Real.rpow_mul (by positivity), mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_two, div_pow]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have h5 : (2 : ℝ) ^ alphaExp ε ≤ 4 := by
        calc (2 : ℝ) ^ alphaExp ε ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hα2
          _ = 4 := by norm_num
      calc (latticeSymbol ε p)⁻¹ ≤ ((‖p‖ / 2) ^ alphaExp ε)⁻¹ := inv_anti₀ (by positivity) h4
        _ = 2 ^ alphaExp ε * ‖p‖ ^ (-alphaExp ε) := by
          rw [Real.div_rpow hn.le zero_le_two, inv_div, Real.rpow_neg hn.le, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
    have h6 : ‖p‖ ^ (-alphaExp ε) = R ^ alphaExp ε * ‖R • p‖ ^ (-alphaExp ε) := by
      rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le hn.le, ← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]
    have h7 := rpow_neg_le (norm_pos_iff.2 (smul_ne_zero hR.ne' hp0)) hα1 hα2
    calc _ ≤ Real.exp (-(1 / 4) * ‖R • p‖ ^ 2) * (4 * (R ^ alphaExp ε * ‖R • p‖ ^ (-alphaExp ε))) := by
          rw [← h6]
          exact mul_le_mul h2 h3 (inv_nonneg.2 (Real.rpow_nonneg (Fourier.lapSymbol_nonneg p) _)) (Real.exp_pos _).le
      _ ≤ Real.exp (-(1 / 4) * ‖R • p‖ ^ 2) * (4 * (R ^ alphaExp ε * (‖R • p‖ ^ (-(3 / 2) : ℝ) + ‖R • p‖ ^ (-2 : ℝ)))) := by gcongr
      _ = _ := by
          unfold majorant
          ring
  have hint : Integrable fun p : Space => 4 * R ^ alphaExp ε * majorant (R • p) := (integrable_majorant.comp_smul hR.ne').const_mul _
  have h1 : ∫ p in brillouinZone, Real.exp (-R ^ 2 * lapSymbol p) * (latticeSymbol ε p)⁻¹ ≤ ∫ p in brillouinZone, 4 * R ^ alphaExp ε * majorant (R • p) := by
    refine integral_mono_of_nonneg (.of_forall fun p => ?_) hint.integrableOn ?_
    · exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Real.rpow_nonneg (Fourier.lapSymbol_nonneg p) _))
    · filter_upwards [ae_restrict_mem Fourier.measurableSet_brillouinZone, ae_restrict_of_ae (Measure.ae_ne volume (0 : Space))] with p hp hp0 using hpt p hp hp0
  have h2 : ∫ p in brillouinZone, 4 * R ^ alphaExp ε * majorant (R • p) ≤ ∫ p, 4 * R ^ alphaExp ε * majorant (R • p) :=
    setIntegral_le_integral hint (.of_forall fun p => mul_nonneg (by positivity) (majorant_nonneg _))
  have h3 : ∫ p, 4 * R ^ alphaExp ε * majorant (R • p) = 4 * I * R ^ (alphaExp ε - 3) := by
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume majorant R (hR := hR.le), finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← hI,
      Real.rpow_sub hR, ← Real.rpow_natCast R 3]
    push_cast
    ring
  calc _ ≤ (2 * Real.pi)⁻¹ ^ 3 * (4 * I * R ^ (alphaExp ε - 3)) := mul_le_mul_of_nonneg_left ((h1.trans h2).trans_eq h3) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.PressureComparison
