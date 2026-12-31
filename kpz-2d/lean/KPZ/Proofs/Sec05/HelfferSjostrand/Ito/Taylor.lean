module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor estimates for the finite-dimensional tests in (2.4)
-/

open Set

namespace KPZ.Foundations.ItoMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ψ : E → ℝ} {C : ℝ} {N : ℕ}

private theorem line_deriv (hψ : ContDiff ℝ 3 ψ) (x v : E) (r : ℝ) {j : ℕ}
    (hj : j ≤ 3) :
    iteratedDeriv j (fun q : ℝ => ψ (x + q • v)) r =
      iteratedFDeriv ℝ j ψ (x + r • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have he : (fun q : ℝ => ψ (x + q • v)) =
      (fun z => ψ (x + z)) ∘ L := rfl
  rw [he, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right,
    iteratedFDeriv_comp_add_left]
  · simp [L]
  · fun_prop
  · exact_mod_cast hj

/-- The second-order Taylor polynomial has a cubic, polynomially weighted error. -/
private theorem taylor_bound (hψ : ContDiff ℝ 3 ψ) (hC : 0 ≤ C)
    (h₃ : ∀ y, ‖iteratedFDeriv ℝ 3 ψ y‖ ≤ C * (1 + ‖y‖) ^ N) (x v : E) :
    ‖ψ (x + v) - (ψ x + fderiv ℝ ψ x v +
      iteratedFDeriv ℝ 2 ψ x ![v, v] / 2)‖ ≤
      C * (1 + ‖x‖ + ‖v‖) ^ N * ‖v‖ ^ 3 := by
  let f := fun q : ℝ => ψ (x + q • v)
  have hf : ContDiff ℝ 3 f := by dsimp [f]; fun_prop
  have hi : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hw (j : ℕ) (hj : j ≤ 3) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j f (Icc 0 1) q =
        iteratedFDeriv ℝ j ψ (x + q • v) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hi (hf.of_le (by exact_mod_cast hj)).contDiffAt hq]
    exact line_deriv hψ x v q hj
  have ht := taylor_mean_remainder_bound (n := 2) (f := f)
    (a := 0) (b := 1) (x := 1) (C := C * (1 + ‖x‖ + ‖v‖)^N * ‖v‖^3)
    zero_le_one hf.contDiffOn (right_mem_Icc.mpr zero_le_one)
    (fun q hq => by
      rw [hw 3 (by decide) q hq]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      refine (h₃ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      apply pow_le_pow_left₀ (by positivity)
      calc
        1 + ‖x + q • v‖ ≤ 1 + (‖x‖ + ‖q • v‖) := by gcongr; exact norm_add_le _ _
        _ ≤ 1 + ‖x‖ + ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hq.1]
          nlinarith [hq.2, norm_nonneg v])
  rw [show (2 : ℕ) = 1 + 1 by decide, taylorWithinEval_succ,
    show (1 : ℕ) = 0 + 1 by decide] at ht
  rw [taylorWithinEval_succ, taylor_within_zero_eval,
    hw 1 (by decide) 0 (left_mem_Icc.mpr zero_le_one),
    hw 2 (by decide) 0 (left_mem_Icc.mpr zero_le_one)] at ht
  have hv : (fun _ : Fin 2 => v) = ![v, v] := by
    ext i
    fin_cases i <;> rfl
  norm_num [f, hv, iteratedFDeriv_one_apply] at ht
  rw [Real.norm_eq_abs]
  calc
    _ ≤ C * (1 + ‖x‖ + ‖v‖) ^ N * ‖v‖ ^ 3 / 2 := by
      convert ht using 1
      congr 1
      ring
    _ ≤ _ := by
      apply div_le_self _ (by norm_num)
      positivity

/-- A polynomial bound on the next derivative controls differences on a segment. -/
public theorem derivative_diff_bound (hψ : ContDiff ℝ 3 ψ) (hC : 0 ≤ C)
    {j : ℕ} (hj : j + 1 ≤ 3)
    (h : ∀ y, ‖iteratedFDeriv ℝ (j + 1) ψ y‖ ≤ C * (1 + ‖y‖) ^ N) (x y : E) :
    ‖iteratedFDeriv ℝ j ψ y - iteratedFDeriv ℝ j ψ x‖ ≤
      C * (1 + ‖x‖ + ‖y‖) ^ N * ‖y - x‖ := by
  let R := ‖x‖ + ‖y‖
  have hx : x ∈ Metric.closedBall (0 : E) R := by
    simp [R]
  have hy : y ∈ Metric.closedBall (0 : E) R := by
    simp [R]
  have hc : Convex ℝ (Metric.closedBall (0 : E) R) := convex_closedBall _ _
  apply hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hx hy
  · intro z _
    exact (hψ.differentiable_iteratedFDeriv (by exact_mod_cast (show j < 3 by omega))) z
  · intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    refine (h z).trans ?_
    have hz' : ‖z‖ ≤ R := by simpa using hz
    have hh : 1 + ‖z‖ ≤ 1 + ‖x‖ + ‖y‖ := by dsimp [R] at hz'; linarith
    gcongr

/-- Operator norm control of a Hessian entry. -/
public theorem hessian_le (x u v : E) :
    ‖iteratedFDeriv ℝ 2 ψ x ![u, v]‖ ≤
      ‖iteratedFDeriv ℝ 2 ψ x‖ * ‖u‖ * ‖v‖ := by
  simpa [Fin.prod_univ_two, mul_assoc] using
    (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 ψ x) ![u, v])

/-- Keeping the noise alone in the quadratic term preserves cubic order
when the drift is of order `a²` and the noise is of order `a`. -/
public theorem split_taylor_bound (hψ : ContDiff ℝ 3 ψ) (hC : 0 ≤ C)
    (hgrowth : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ C * (1 + ‖y‖) ^ N)
    (x g r : E) {a w : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : 1 ≤ w)
    (hx : 1 + ‖x‖ ≤ w) (hg : ‖g‖ ≤ a * w) (hr : ‖r‖ ≤ a ^ 2 * w) :
    ‖ψ (x + (g + r)) - (ψ x + fderiv ℝ ψ x g + fderiv ℝ ψ x r +
      iteratedFDeriv ℝ 2 ψ x ![g, g] / 2)‖ ≤
      (C * (3 ^ N * 8 + 2)) * a ^ 3 * w ^ (N + 3) := by
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have ha₂ : a ^ 2 ≤ a := by nlinarith
  have hv : ‖g + r‖ ≤ 2 * a * w := by
    refine (norm_add_le _ _).trans ?_
    have hh := mul_le_mul_of_nonneg_right ha₂ hw₀
    linarith
  have hrad : 1 + ‖x‖ + ‖g + r‖ ≤ 3 * w := by
    have hh := mul_le_mul_of_nonneg_right ha' hw₀
    linarith
  have ht := taylor_bound hψ hC (hgrowth 3 le_rfl) x (g + r)
  have ht' : C * (1 + ‖x‖ + ‖g + r‖) ^ N * ‖g + r‖ ^ 3 ≤
      C * (3 ^ N * 8) * a ^ 3 * w ^ (N + 3) := by
    calc
      _ ≤ C * (3 * w) ^ N * (2 * a * w) ^ 3 := by gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring
  let H := iteratedFDeriv ℝ 2 ψ x
  have hh : ‖H‖ ≤ C * w ^ N := by
    refine (hgrowth 2 (by decide) x).trans ?_
    gcongr
  have hcross : H ![g + r, g + r] - H ![g, g] =
      H ![g, r] + H ![r, g] + H ![r, r] := by
    simp only [H, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
      add_apply]
    ring
  have hb (u v : E) (hu : ‖u‖ ≤ a * w) (hv' : ‖v‖ ≤ a ^ 2 * w) :
      ‖H ![u, v]‖ ≤ C * a ^ 3 * w ^ (N + 3) := by
    refine (hessian_le (ψ := ψ) x u v).trans ?_
    calc
      _ ≤ C * w ^ N * (a * w) * (a ^ 2 * w) := by gcongr
      _ = C * a ^ 3 * w ^ (N + 2) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; omega
  have hbr : ‖r‖ ≤ a * w := hr.trans (mul_le_mul_of_nonneg_right ha₂ hw₀)
  have hb' : ‖H ![r, g]‖ ≤ C * a ^ 3 * w ^ (N + 3) := by
    refine (hessian_le (ψ := ψ) x r g).trans ?_
    calc
      _ ≤ C * w ^ N * (a ^ 2 * w) * (a * w) := by gcongr
      _ = C * a ^ 3 * w ^ (N + 2) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; omega
  have hquad : ‖(H ![g + r, g + r] - H ![g, g]) / 2‖ ≤
      2 * C * a ^ 3 * w ^ (N + 3) := by
    rw [norm_div, hcross, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [norm_add_le (H ![g, r] + H ![r, g]) (H ![r, r]),
      norm_add_le (H ![g, r]) (H ![r, g]), hb g r hg hr, hb r r hbr hr, hb',
      show 0 ≤ C * a ^ 3 * w ^ (N + 3) by positivity]
  rw [show ψ (x + (g + r)) - (ψ x + (fderiv ℝ ψ x) g + (fderiv ℝ ψ x) r +
      H ![g, g] / 2) =
      (ψ (x + (g + r)) - (ψ x + (fderiv ℝ ψ x) (g + r) + H ![g + r, g + r] / 2)) +
        (H ![g + r, g + r] - H ![g, g]) / 2 by rw [map_add]; ring]
  refine (norm_add_le _ _).trans ((add_le_add (ht.trans ht') hquad).trans_eq ?_)
  ring

end KPZ.Foundations.ItoMean
