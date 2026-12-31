module

public import Phi44Eps.Statements.Foundations.FndA.LeeYang
public import Phi44Eps.Proofs.Foundations.LeeYang.Transform
import Phi44Eps.Proofs.Foundations.Convergence.WeakConvergence
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Limits of laws with a product formula

Target `newmanProductLimit : Phi44Eps.NewmanProductLimit.Stmt` (background F7; paper `paper/phi44eps.tex`, line 835: "a limit in law of such variables with bounded
variances").

* `norm_newmanTransform_le`: bounds of `e^{vz²/2} ∏_j (1 + u_j z²)`.
* `IsNewmanProduct.le_second_moment`: `v + 2∑_j u_j ≤ E[X²]`, from the transform at small imaginary arguments. (Equality holds, but is not needed.)
* `IsNewmanProduct.integral_exp_abs_le`: `E[e^{c|X|}] ≤ 2 e^{c²(v + 2∑_j u_j)/2}`.
* `newmanProductLimit`: these bounds are uniform along the sequence, so the exponential moments are uniformly bounded and the transforms converge for every `z ∈ ℂ`;
  `IsNewmanFunction.of_tendsto` gives the product formula of the limit.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

namespace LeeYang

/-! ### Bounds of the transform -/

theorem norm_newmanTransform_le {v c : ℝ} {u : ℕ → ℝ} {z : ℂ} (hv : 0 ≤ v) (hu : Summable u) (hz : (z ^ 2).re ≤ c)
    (h : ∀ j, ‖1 + (u j : ℂ) * z ^ 2‖ ≤ Real.exp (u j * c)) : ‖newmanTransform v u z‖ ≤ Real.exp ((v + 2 * ∑' j, u j) * c / 2) := by
  have h1 : ‖∏' j, (1 + (u j : ℂ) * z ^ 2)‖ ≤ Real.exp ((∑' j, u j) * c) := by
    refine le_of_tendsto_of_tendsto' (multipliable_one_add_mul_sq hu z).hasProd.norm (hu.hasSum.mul_right c).rexp fun t => ?_
    exact prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => h j
  have h2 : ‖Complex.exp (v * z ^ 2 / 2)‖ ≤ Real.exp (v * c / 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have e : ((v : ℂ) * z ^ 2 / 2).re = v * (z ^ 2).re / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.re_ofReal_mul]
    rw [e]
    have := mul_le_mul_of_nonneg_left hz hv
    linarith
  rw [newmanTransform, norm_mul]
  refine (mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem norm_newmanTransform_ofReal_le {v : ℝ} {u : ℕ → ℝ} (hv : 0 ≤ v) (h0 : ∀ j, 0 ≤ u j) (hu : Summable u) (t : ℝ) :
    ‖newmanTransform v u t‖ ≤ Real.exp ((v + 2 * ∑' j, u j) * t ^ 2 / 2) := by
  refine norm_newmanTransform_le hv hu ?_ fun j => ?_
  · rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by have := h0 j; positivity)]
    linarith [Real.add_one_le_exp (u j * t ^ 2)]

private theorem norm_newmanTransform_mul_I_le {v : ℝ} {u : ℕ → ℝ} (hv : 0 ≤ v) (hu : Summable u) {t : ℝ} (ht : ∀ j, u j * t ^ 2 ≤ 1) :
    ‖newmanTransform v u (t * Complex.I)‖ ≤ Real.exp (-((v + 2 * ∑' j, u j) * t ^ 2 / 2)) := by
  have e : ((t : ℂ) * Complex.I) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  refine (norm_newmanTransform_le (c := -t ^ 2) hv hu ?_ fun j => ?_).trans_eq (by congr 1; ring)
  · rw [e, Complex.ofReal_re]
  · rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht j])]
    linarith [Real.add_one_le_exp (u j * -t ^ 2)]

/-! ### Moments of a law with a product formula -/

section Moments

variable {ν : Measure ℝ} {v : ℝ} {u : ℕ → ℝ}

theorem norm_cexp_mul_le (z : ℂ) (s : ℝ) : ‖Complex.exp (z * s)‖ ≤ Real.exp (‖z‖ * |s|) := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_mul_ofReal]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg s))

theorem integrable_cexp_mul (h : ∀ C : ℝ, Integrable (fun s => Real.exp (C * |s|)) ν) (z : ℂ) : Integrable (fun s : ℝ => Complex.exp (z * s)) ν :=
  (h ‖z‖).mono' (by fun_prop) (Eventually.of_forall (norm_cexp_mul_le z))

private theorem integrable_sq (h : ∀ C : ℝ, Integrable (fun s => Real.exp (C * |s|)) ν) : Integrable (fun s : ℝ => s ^ 2) ν := by
  refine ((h 1).const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  have := Real.quadratic_le_exp_of_nonneg (abs_nonneg s)
  rw [Real.norm_of_nonneg (sq_nonneg s), ← sq_abs, one_mul]
  linarith [abs_nonneg s]

theorem transform_eq (h : IsNewmanProduct ν v u) (z : ℂ) : ∫ s, Complex.exp (z * s) ∂ν = newmanTransform v u z := (h.transform z).2

/-- `v + 2∑_j u_j ≤ E[X²]`. -/
theorem le_second_moment (h : IsNewmanProduct ν v u) : v + 2 * ∑' j, u j ≤ ∫ s, s ^ 2 ∂ν := by
  have := h.isProbabilityMeasure
  set M := ∫ s, s ^ 2 ∂ν
  set W := ∑' j, u j
  set S := v + 2 * W with hS
  have hW : 0 ≤ W := tsum_nonneg h.nonneg_seq
  have hM : 0 ≤ M := integral_nonneg fun s => sq_nonneg s
  have hS0 : 0 ≤ S := by linarith [h.nonneg]
  have huW : ∀ j, u j ≤ W := fun j => h.summable.le_tsum j fun i _ => h.nonneg_seq i
  -- the inequality for one small `x = t²`
  have key : ∀ x : ℝ, 0 < x → x * (W + 1) ≤ 1 → S - M ≤ x * (M * S) / 2 := by
    intro x hx hxW
    have hsq : √x ^ 2 = x := Real.sq_sqrt hx.le
    have h1 : ∀ j, u j * √x ^ 2 ≤ 1 := fun j => by
      rw [hsq]
      nlinarith [huW j]
    have h2 := norm_newmanTransform_mul_I_le h.nonneg h.summable h1
    rw [hsq, ← transform_eq h] at h2
    have h3 : 1 - x * M / 2 ≤ (∫ s, Complex.exp (√x * Complex.I * s) ∂ν).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_cexp_mul h.expMoments _)]
      have e : 1 - x * M / 2 = ∫ s, (1 - x / 2 * s ^ 2) ∂ν := by
        rw [integral_sub (integrable_const _) ((integrable_sq h.expMoments).const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
        ring
      rw [e]
      refine integral_mono ((integrable_const _).sub ((integrable_sq h.expMoments).const_mul _))
        (Complex.reCLM.integrable_comp (integrable_cexp_mul h.expMoments _)) fun s => ?_
      have e2 : Complex.exp (√x * Complex.I * s) = Complex.exp ((√x * s : ℝ) * Complex.I) := by
        congr 1
        push_cast
        ring
      dsimp only
      rw [e2, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
      have := Real.one_sub_sq_div_two_le_cos (x := √x * s)
      rw [mul_pow, hsq] at this
      linarith
    have h4 : 1 - x * M / 2 ≤ Real.exp (-(S * x / 2)) := h3.trans ((Complex.re_le_norm _).trans h2)
    have h5 : (1 - x * M / 2) * (1 + S * x / 2) ≤ 1 := by
      have h6 : 1 + S * x / 2 ≤ Real.exp (S * x / 2) := by linarith [Real.add_one_le_exp (S * x / 2)]
      calc (1 - x * M / 2) * (1 + S * x / 2) ≤ Real.exp (-(S * x / 2)) * (1 + S * x / 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ Real.exp (-(S * x / 2)) * Real.exp (S * x / 2) := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h7 : x * (S - M) ≤ x * (x * (M * S) / 2) := by linear_combination 2 * h5
    exact le_of_mul_le_mul_left h7 hx
  by_contra hlt
  push Not at hlt
  have hMS : 0 ≤ M * S := mul_nonneg hM hS0
  have hd : 0 < S - M := sub_pos.2 hlt
  set x := min (1 / (W + 1)) ((S - M) / (M * S + 1))
  have hx : 0 < x := lt_min (by positivity) (by positivity)
  have hx1 : x * (W + 1) ≤ 1 := by
    have := min_le_left (1 / (W + 1)) ((S - M) / (M * S + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  have hx2 : x * (M * S + 1) ≤ S - M := by
    have := min_le_right (1 / (W + 1)) ((S - M) / (M * S + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  have := key x hx hx1
  linarith

/-- `E[e^{c|X|}] ≤ 2 e^{c²(v + 2∑_j u_j)/2}`. -/
theorem integral_exp_abs_le (h : IsNewmanProduct ν v u) (c : ℝ) :
    ∫ s, Real.exp (c * |s|) ∂ν ≤ 2 * Real.exp ((v + 2 * ∑' j, u j) * c ^ 2 / 2) := by
  have hint : ∀ t : ℝ, Integrable (fun s : ℝ => Real.exp (t * s)) ν := fun t =>
    (h.expMoments |t|).mono' (by fun_prop) (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← abs_mul]
      exact le_abs_self _)
  have h1 : ∀ t : ℝ, ∫ s, Real.exp (t * s) ∂ν ≤ Real.exp ((v + 2 * ∑' j, u j) * t ^ 2 / 2) := fun t => by
    have e : ((∫ s, Real.exp (t * s) ∂ν : ℝ) : ℂ) = newmanTransform v u t := by
      rw [← transform_eq h, ← integral_complex_ofReal]
      simp only [Complex.ofReal_exp, Complex.ofReal_mul]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact norm_newmanTransform_ofReal_le h.nonneg h.nonneg_seq h.summable t
  calc ∫ s, Real.exp (c * |s|) ∂ν ≤ ∫ s, (Real.exp (c * s) + Real.exp (-c * s)) ∂ν := by
        refine integral_mono (h.expMoments c) ((hint c).add (hint (-c))) fun s => ?_
        rcases abs_choice s with hs | hs
        · simp only [hs]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · simp only [hs, mul_neg, neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = ∫ s, Real.exp (c * s) ∂ν + ∫ s, Real.exp (-c * s) ∂ν := integral_add (hint c) (hint (-c))
    _ ≤ _ := by
        have h2 := h1 (-c)
        rw [neg_sq] at h2
        linarith [h1 c]

end Moments

end LeeYang

open _root_.Phi44Eps.Proofs.LeeYang in
/-- **Limits of laws with a product formula** (background F7, line 835). -/
theorem newmanProductLimit : Phi44Eps.NewmanProductLimit.Stmt := by
  intro ν' vs us ν C hν' hC hν hlim
  let μ : ℕ → ProbabilityMeasure ℝ := fun k => ⟨ν' k, (hν' k).isProbabilityMeasure⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨ν, hν⟩
  have hw : Tendsto μ atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hlim
  have hS : ∀ k, vs k + 2 * ∑' j, us k j ≤ C := fun k => (le_second_moment (hν' k)).trans (hC k)
  have hexp' : ∀ (c : ℝ) (k : ℕ), ∫ s, Real.exp (c * |s|) ∂ν' k ≤ 2 * Real.exp (C * c ^ 2 / 2) := fun c k =>
    (integral_exp_abs_le (hν' k) c).trans (by gcongr; exact hS k)
  have hexp : ∀ c : ℝ, Integrable (fun s => Real.exp (c * |s|)) ν := fun c =>
    Convergence.integrable_of_tendsto hw (by fun_prop) (fun s => (Real.exp_pos _).le) (Eventually.of_forall fun k => ⟨(hν' k).expMoments c, hexp' c k⟩)
  have hreal : ∀ (F : ℝ → ℝ) (c : ℝ), Continuous F → (∀ s, |F s| ≤ Real.exp (c * |s|)) → Tendsto (fun k => ∫ s, F s ∂ν' k) atTop (𝓝 (∫ s, F s ∂ν)) := by
    intro F c hF hb
    have hsq : ∀ s, F s ^ 2 ≤ Real.exp (2 * c * |s|) := fun s => by
      rw [← sq_abs, show 2 * c * |s| = c * |s| + c * |s| by ring, Real.exp_add, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb s) 2
    have hi : ∀ ρ : Measure ℝ, Integrable (fun s => Real.exp (2 * c * |s|)) ρ → Integrable (fun s => F s ^ 2) ρ := fun ρ hρ =>
      hρ.mono' (by fun_prop) (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq s)
    exact Convergence.tendsto_integral_of_sq_bound hw hF
      (Eventually.of_forall fun k => ⟨hi _ ((hν' k).expMoments _), (integral_mono (hi _ ((hν' k).expMoments _)) ((hν' k).expMoments _) hsq).trans (hexp' _ k)⟩)
      (hi _ (hexp _))
  have htrans : ∀ z : ℂ, Tendsto (fun k => ∫ s, Complex.exp (z * s) ∂ν' k) atTop (𝓝 (∫ s, Complex.exp (z * s) ∂ν)) := by
    intro z
    have e : ∀ ρ : Measure ℝ, Integrable (fun s : ℝ => Complex.exp (z * s)) ρ →
        ∫ s, Complex.exp (z * s) ∂ρ = ((∫ s, (Complex.exp (z * s)).re ∂ρ : ℝ) : ℂ) + ((∫ s, (Complex.exp (z * s)).im ∂ρ : ℝ) : ℂ) * Complex.I :=
      fun ρ hρ => (integral_re_add_im hρ).symm
    rw [e _ (integrable_cexp_mul hexp z)]
    simp only [fun k => e _ (integrable_cexp_mul (hν' k).expMoments z)]
    have h1 := hreal (fun s => (Complex.exp (z * s)).re) ‖z‖ (by fun_prop) fun s => (Complex.abs_re_le_norm _).trans (norm_cexp_mul_le z s)
    have h2 := hreal (fun s => (Complex.exp (z * s)).im) ‖z‖ (by fun_prop) fun s => (Complex.abs_im_le_norm _).trans (norm_cexp_mul_le z s)
    exact ((Complex.continuous_ofReal.tendsto _).comp h1).add (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const _)
  obtain ⟨v, u, hv, hu0, hus, -, hF⟩ := IsNewmanFunction.of_tendsto
    (fun k => ⟨vs k, us k, (hν' k).nonneg, (hν' k).nonneg_seq, (hν' k).summable, hS k, transform_eq (hν' k)⟩) htrans
  exact ⟨v, u, hν, hexp, hv, hu0, hus, fun z => ⟨multipliable_one_add_mul_sq hus z, hF z⟩⟩

end Phi44Eps.Proofs
