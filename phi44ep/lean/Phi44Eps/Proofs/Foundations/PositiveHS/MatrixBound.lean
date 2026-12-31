module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The exponential of `-t (1 - P)` for a matrix with row sums less than one

Let `P` have nonnegative entries and row sums of at most `q < 1`. Then `1 - P` is invertible, the entries of `e^{-t(1-P)}` decay exponentially, and `∫₀^∞ e^{-t(1-P)} dt = (1-P)⁻¹`
(paper `paper/phi44eps.tex`, lines 8113 and 8143–8147, where `P = D_{r,R} G_r` and `𝒮 = 1 - P`).
-/

open MeasureTheory Set Filter
open scoped Topology Matrix

namespace Phi44Eps.Proofs.PositiveHS

variable {X : Type*} [Fintype X] [DecidableEq X]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem norm_lt_one {P : Matrix X X ℝ} (h0 : ∀ x y, 0 ≤ P x y) {q : ℝ} (hq : q < 1) (hr : ∀ x, ∑ y, P x y ≤ q) : ‖P‖ < 1 := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun x => ∑ y, ‖P x y‖₊) < 1 := by
    refine (Finset.sup_lt_iff (by simp)).2 fun x _ => ?_
    rw [← NNReal.coe_lt_coe]
    push_cast
    simp only [Real.norm_of_nonneg (h0 _ _)]
    exact (hr x).trans_lt hq
  exact_mod_cast h

private theorem abs_entry_le (A : Matrix X X ℝ) (x y : X) : |A x y| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A x y‖₊ ≤ ∑ y, ‖A x y‖₊ := Finset.single_le_sum (f := fun y => ‖A x y‖₊) (fun _ _ => zero_le) (Finset.mem_univ y)
  have h2 := h1.trans (Finset.le_sup (f := fun x => ∑ y, ‖A x y‖₊) (Finset.mem_univ x))
  exact_mod_cast h2

private theorem norm_exp_le {P : Matrix X X ℝ} {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    |NormedSpace.exp (t • (P - 1)) x y| ≤ Real.exp (-(1 - ‖P‖) * t) := by
  have instNonemptySites : Nonempty X := ⟨x⟩
  have e : NormedSpace.exp (t • (P - 1)) = Real.exp (-t) • NormedSpace.exp (t • P) := by
    have h1 : t • (P - 1) = t • P + algebraMap ℝ (Matrix X X ℝ) (-t) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul, sub_eq_add_neg]
    have h2 : NormedSpace.exp (algebraMap ℝ (Matrix X X ℝ) (-t)) = algebraMap ℝ (Matrix X X ℝ) (Real.exp (-t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix X X ℝ) (-t)).symm
    rw [h1, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right (-t) (t • P)), h2, ← Algebra.commutes]
    exact (Algebra.smul_def _ _).symm
  refine (abs_entry_le _ x y).trans ?_
  rw [e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : ‖NormedSpace.exp (t • P)‖ ≤ Real.exp (t * ‖P‖) := by
    have h3 : HasSum (fun n : ℕ => (t * ‖P‖) ^ n / n.factorial) (Real.exp (t * ‖P‖)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [NormedSpace.exp_eq_tsum ℝ]
    refine tsum_of_norm_bounded h3 fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((norm_pow_le _ n).trans_eq ?_) (by positivity)
    rw [norm_smul, Real.norm_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- The matrix `e^{-t(1-P)}`: decay of the entries and the integral over the time. -/
public theorem exists_decay {P : Matrix X X ℝ} (h0 : ∀ x y, 0 ≤ P x y) (hr : ∃ q < (1 : ℝ), ∀ x, ∑ y, P x y ≤ q) :
    IsUnit (1 - P).det ∧ ∃ c : ℝ, 0 < c ∧ (∀ t : ℝ, 0 ≤ t → ∀ x y, |NormedSpace.exp (t • (P - 1)) x y| ≤ Real.exp (-c * t)) ∧
      ∀ x y, IntegrableOn (fun t : ℝ => NormedSpace.exp (t • (P - 1)) x y) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • (P - 1)) x y = (1 - P)⁻¹ x y := by
  obtain ⟨q, hq, hr⟩ := hr
  have hP := norm_lt_one h0 hq hr
  have hu : IsUnit (1 - P).det := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_norm_lt_one hP)
  have hc : 0 < 1 - ‖P‖ := sub_pos.2 hP
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (P - 1))) (NormedSpace.exp (t • (P - 1)) * (P - 1)) t := hasDerivAt_exp_smul_const (P - 1) t
  have hent (x y : X) (t : ℝ) : HasDerivAt (fun t : ℝ => -(NormedSpace.exp (t • (P - 1)) * (1 - P)⁻¹) x y) (NormedSpace.exp (t • (P - 1)) x y) t := by
    have h1 := ((hd t).mul_const (1 - P)⁻¹).neg
    have h2 : -(NormedSpace.exp (t • (P - 1)) * (P - 1) * (1 - P)⁻¹) = NormedSpace.exp (t • (P - 1)) := by
      rw [← neg_mul, ← mul_neg, neg_sub, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
    rw [h2] at h1
    let L : Matrix X X ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ x y
    exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h1
  have hle (t : ℝ) (ht : 0 ≤ t) (x y : X) : |NormedSpace.exp (t • (P - 1)) x y| ≤ Real.exp (-(1 - ‖P‖) * t) := norm_exp_le ht x y
  have hcont (x y : X) : Continuous fun t : ℝ => NormedSpace.exp (t • (P - 1)) x y := by
    have h : Continuous fun t : ℝ => NormedSpace.exp (t • (P - 1)) := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    exact h.matrix_elem x y
  have hi (x y : X) : IntegrableOn (fun t : ℝ => NormedSpace.exp (t • (P - 1)) x y) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc).mono' (hcont x y).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hle t (le_of_lt ht) x y))
  refine ⟨hu, 1 - ‖P‖, hc, hle, fun x y => ⟨hi x y, ?_⟩⟩
  have hdecay (x y : X) : Tendsto (fun t : ℝ => NormedSpace.exp (t • (P - 1)) x y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hle t ht x y) ?_
    have h1 : Tendsto (fun t : ℝ => -(1 - ‖P‖) * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
    exact Real.tendsto_exp_atBot.comp h1
  have hlim : Tendsto (fun t : ℝ => -(NormedSpace.exp (t • (P - 1)) * (1 - P)⁻¹) x y) atTop (𝓝 0) := by
    simp only [Matrix.mul_apply]
    have h1 : Tendsto (fun t : ℝ => ∑ z, NormedSpace.exp (t • (P - 1)) x z * (1 - P)⁻¹ z y) atTop (𝓝 (∑ z, 0 * (1 - P)⁻¹ z y)) :=
      tendsto_finsetSum _ fun z _ => (hdecay x z).mul_const _
    simpa using h1.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hent x y t) (hi x y) hlim
  rw [h]
  simp

end Phi44Eps.Proofs.PositiveHS
