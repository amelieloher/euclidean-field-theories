module

public import Phi44.Proofs.S12.Transfers.Operators
public import Phi44.Proofs.S12.Transfers.Expansion
import Phi44.Proofs.S1314.TwoGrad.KernelContraction
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Norm bounds for the additive transfer operators

The one-link error estimate is stable under conditional integration,
as used in Proposition 12.3, paper lines 4084–4086.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Transfers

/-- The nonnegative square root of the squared Euclidean norm. -/
@[expose] public noncomputable def vectorRoot {I : Type*} [Fintype I] (v : I → ℂ) : ℝ≥0∞ :=
  vectorSq v ^ (1 / 2 : ℝ)

public theorem vectorRoot_sq {I : Type*} [Fintype I] (v : I → ℂ) :
    vectorRoot v ^ (2 : ℕ) = vectorSq v := by
  rw [vectorRoot, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

public theorem vectorRoot_zero {I : Type*} [Fintype I] : vectorRoot (0 : I → ℂ) = 0 := by
  simp [vectorRoot, vectorSq]

private theorem vectorRoot_eq {I : Type*} [Fintype I] (v : I → ℂ) :
    vectorRoot v = ‖WithLp.toLp 2 v‖ₑ := by
  have he : ‖WithLp.toLp 2 v‖ₑ ^ (2 : ℕ) = vectorSq v := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      vectorSq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  rw [vectorRoot, ← he, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

public theorem vectorRoot_add {I : Type*} [Fintype I] (v w : I → ℂ) :
    vectorRoot (v + w) ≤ vectorRoot v + vectorRoot w := by
  simp only [vectorRoot_eq]
  exact enorm_add_le _ _

/-- Pull a nonnegative constant out of the squared vector norm. -/
public theorem vectorSq_const_mul {I : Type*} [Fintype I] (v : I → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    vectorSq (fun u => (c : ℂ) * v u) = ENNReal.ofReal (c ^ 2) * vectorSq v := by
  rw [vectorSq, vectorSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc,
      ← ENNReal.ofReal_pow hc]

variable (Ch : ObservationChain) (J W : Ch.LinkFamily) (i : ℕ) (hi : i ≤ Ch.M)
  (hDom : ∀ z, IsProbabilityMeasure (Ch.stepLaw i hi z) ∧
    ∃ c : ℝ≥0∞, c < ∞ ∧ Ch.stepLaw i hi z ≤ c • Ch.extLaw i)
  (hJ : ∀ u v, Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))
  (hW : ∀ u v, Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      W i p.1 p.2 u v))
  (BJ BW : ℝ)
  (hBJ : ∀ z x u v, |J i z x u v| ≤ BJ)
  (hBW : ∀ z x u v, |W i z x u v| ≤ BW)

include hDom hJ hW hBJ hBW in
/-- Jensen's inequality for the difference between two conditional link operators. -/
public theorem rowStep_sub_sq (F : rowSpace Ch i) (z : TorusField (Ch.extSide (i + 1))) {ε : ℝ}
    (hError : ∀ x v, vectorSq (act (W i z x - J i z x)ᵀ v) ≤
      ENNReal.ofReal (ε ^ 2) * vectorSq v) :
    vectorSq (rowStep Ch W i hi F.val z - rowStep Ch J i hi F.val z) ≤
      ENNReal.ofReal (ε ^ 2) * ∫⁻ x, vectorSq (F.val x) ∂Ch.stepLaw i hi z := by
  let μ := Ch.stepLaw i hi z
  let D (x : TorusField (Ch.extSide i)) := act (W i z x - J i z x)ᵀ (F.val x)
  have he (x : TorusField (Ch.extSide i)) (y : TorusSite (Ch.extSide (i + 1))) :
      D x y = act (W i z x)ᵀ (F.val x) y - act (J i z x)ᵀ (F.val x) y := by
    simp only [D, act, Matrix.transpose_apply, Matrix.sub_apply, Complex.ofReal_sub, sub_mul,
      Finset.sum_sub_distrib]
  have hiJ y := rowIntegrand_integrable Ch J i hi hDom hJ BJ hBJ F z y
  have hiW y := rowIntegrand_integrable Ch W i hi hDom hW BW hBW F z y
  have hD (y : TorusSite (Ch.extSide (i + 1))) : Integrable (fun x => D x y) μ := by
    simp only [he]
    exact (hiW y).sub (hiJ y)
  have hStep (y : TorusSite (Ch.extSide (i + 1))) :
      (rowStep Ch W i hi F.val z - rowStep Ch J i hi F.val z) y = ∫ x, D x y ∂μ := by
    simp only [rowStep, Pi.sub_apply, he]
    exact (integral_sub (hiW y) (hiJ y)).symm
  calc
    _ ≤ ∑ y, ∫⁻ x, ‖D x y‖ₑ ^ 2 ∂μ := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hStep]
      exact TwoGrad.enorm_integral_sq_le μ (hDom z).1.measure_univ.le _ (hD y).aestronglyMeasurable.aemeasurable
    _ = ∫⁻ x, vectorSq (D x) ∂μ := by
      simp only [vectorSq]
      exact (lintegral_finsetSum' _ fun y _ => (hD y).aestronglyMeasurable.aemeasurable.enorm.pow_const _).symm
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun x => hError x (F.val x)

end Phi44.Proofs.Transfers
