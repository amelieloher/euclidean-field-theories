module

public import Phi44.Defs.P1.Continuum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Fourier error caused by the cell phase (paper lines 3401 and 3421). -/

public noncomputable section

open MeasureTheory

namespace Phi44.Proofs.W2

/-- The extra phase in the cell Fourier transform, in the angular convention
of paper line 3421. -/
@[expose] def cellPhase (R : ℝ) (q x : Fin 4 → ℝ) : ℝ :=
  (∑ i, q i * Int.fract (R * x i)) / R

/-- The absolute phase is bounded by `2 |q| / R` in dimension four. -/
theorem cellPhase_abs_le {R : ℝ} (hR : 0 < R) (q x : Fin 4 → ℝ) :
    |cellPhase R q x| ≤ 2 * euclidNorm q / R := by
  rw [cellPhase, abs_div, abs_of_nonneg hR.le]
  apply div_le_div_of_nonneg_right _ hR.le
  have hf (i : Fin 4) : |q i * Int.fract (R * x i)| ≤ |q i| := by
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (R * x i))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
  calc
    _ ≤ ∑ i, |q i * Int.fract (R * x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |q i| := Finset.sum_le_sum fun i _ => hf i
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by unfold euclidNorm; positivity)
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
        (fun _ => (1 : ℝ)) (fun i => |q i|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, Nat.cast_ofNat, mul_one, sq_abs] at h
      rw [mul_pow, euclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      norm_num
      exact h

/-- Multiplying a test function by the cell phase perturbs its Fourier
transform by at most `2 |q| ‖u‖₁ / R`, uniformly over translations of `u`. -/
theorem cellFourier_error {R : ℝ} (hR : 0 < R) {u : (Fin 4 → ℝ) → ℝ} (hu : Integrable u)
    (q : Fin 4 → ℝ) :
    Integrable (fun x => fourierIntegrand u q x * Complex.exp (Complex.I * (cellPhase R q x : ℂ))) ∧
      ‖(∫ x, fourierIntegrand u q x * Complex.exp (Complex.I * (cellPhase R q x : ℂ))) - fourierR4 u q‖ ≤
        (2 * euclidNorm q / R) * ∫ x, |u x| := by
  let E (x : Fin 4 → ℝ) := Complex.exp (Complex.I * (cellPhase R q x : ℂ))
  have he : Measurable E := by
    have hph : Measurable fun x => cellPhase R q x := by
      unfold cellPhase
      have hf (i : Fin 4) : Measurable (fun x : Fin 4 → ℝ => Int.fract (R * x i)) :=
        (measurable_const.mul (measurable_pi_apply i) : Measurable (fun x : Fin 4 → ℝ => R * x i)).fract
      exact (Finset.measurable_sum _ fun i _ => (hf i).const_mul (q i)).div_const R
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hph).const_mul _)
  have hEnorm (x : Fin 4 → ℝ) : ‖E x‖ = 1 := by
    dsimp only [E]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hE (x : Fin 4 → ℝ) : ‖E x - 1‖ ≤ 2 * euclidNorm q / R := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := cellPhase R q x)
    rw [Real.norm_eq_abs] at h
    exact h.trans (cellPhase_abs_le hR q x)
  let F := fourierIntegrand u q
  have hFnorm (x : Fin 4 → ℝ) : ‖F x‖ = |u x| := by
    unfold F fourierIntegrand
    rw [norm_mul, ← mul_neg, mul_comm Complex.I, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hF : Integrable F := by
    have hphase : Continuous (fun x : Fin 4 → ℝ => ∑ i, q i * x i) := by fun_prop
    have hm : Continuous (fun x : Fin 4 → ℝ => Complex.exp (-(Complex.I * ((∑ i, q i * x i : ℝ) : ℂ)))) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hphase).const_mul Complex.I).neg
    apply hu.abs.mono' (hm.aestronglyMeasurable.mul (Complex.ofRealCLM.integrable_comp hu).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => (hFnorm x).le
  have hFE : Integrable (fun x => F x * E x) := by
    apply hu.abs.mono' (hF.aestronglyMeasurable.mul he.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by
      change ‖F x * E x‖ ≤ |u x|
      rw [norm_mul, hEnorm, mul_one, hFnorm]
  refine ⟨hFE, ?_⟩
  change ‖(∫ x, F x * E x) - ∫ x, F x‖ ≤ _
  rw [← integral_sub hFE hF]
  calc
    _ ≤ ∫ x, ‖F x * E x - F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (2 * euclidNorm q / R) * |u x| := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hu.abs.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
      change ‖F x * E x - F x‖ ≤ (2 * euclidNorm q / R) * |u x|
      rw [show F x * E x - F x = F x * (E x - 1) by rw [mul_sub, mul_one], norm_mul, hFnorm, mul_comm _ |u x|]
      exact mul_le_mul_of_nonneg_left (hE x) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

end Phi44.Proofs.W2
