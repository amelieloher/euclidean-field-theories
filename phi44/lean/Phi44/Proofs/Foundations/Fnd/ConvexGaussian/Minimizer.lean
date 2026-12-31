module

public import Phi44.Statements.Foundations.Fnd.Convex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Minimizers under a positive uniform Hessian bound

The minimizer and its critical point equation are used at paper lines 1405 and 1412.
-/

open Set

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem hessian_line {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W)
    (x v : X → ℝ) (t : ℝ) :
    deriv (deriv (fun s : ℝ => W (x + s • v))) t =
      ∑ i, ∑ j, v i * sitePartial i (sitePartial j W) (x + t • v) * v j := by
  let L := fderiv ℝ (fderiv ℝ W) (x + t • v)
  have hD : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hDD : Differentiable ℝ (fderiv ℝ W) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hline (s : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have he (s : ℝ) : deriv (fun r : ℝ => W (x + r • v)) s = fderiv ℝ W (x + s • v) v :=
    ((hD _).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hEval (w : X → ℝ) :
      HasFDerivAt (fun p => fderiv ℝ W p w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp L) (x + t • v) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x + t • v) (hDD _).hasFDerivAt
  have heval (i j : X) : sitePartial i (sitePartial j W) (x + t • v) =
      L (Pi.single i 1) (Pi.single j 1) := by
    change fderiv ℝ (fun p => fderiv ℝ W p (Pi.single j 1)) (x + t • v) (Pi.single i 1) = _
    rw [(hEval (Pi.single j 1)).fderiv]
    rfl
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  rw [show deriv (fun s : ℝ => W (x + s • v)) =
    fun s => fderiv ℝ W (x + s • v) v from funext he]
  simp_rw [heval]
  have hd : deriv (fun s => fderiv ℝ W (x + s • v) v) t = L v v := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      using ((hEval v).comp_hasDerivAt t (hline t)).deriv
  rw [hd]
  change L v v = _
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem tangent_lower {W : (X → ℝ) → ℝ} {c : ℝ}
    (hW : ContDiff ℝ 2 W) (hH : HessianGE c W) (x v : X → ℝ) :
    W x + fderiv ℝ W x v + c / 2 * ∑ i, v i ^ 2 ≤ W (x + v) := by
  let f : ℝ → ℝ := fun t => W (x + t • v)
  let a := c * ∑ i, v i ^ 2
  let q : ℝ → ℝ := fun t => a / 2 * t ^ 2
  have hf : ContDiff ℝ 2 f := by
    exact hW.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => x + t • v))
  have hq (t : ℝ) : HasDerivAt q (a * t) t := by
    convert (hasDerivAt_id t |>.pow 2 |>.const_mul (a / 2)) using 1 <;> simp [id] <;> ring
  have hd (t : ℝ) : deriv (fun s => f s - q s) t = deriv f t - a * t :=
    (((hf.differentiable (by norm_num)) t).hasDerivAt.sub (hq t)).deriv
  have hdd (t : ℝ) : 0 ≤ deriv (deriv (fun s => f s - q s)) t := by
    rw [show deriv (fun s => f s - q s) = fun s => deriv f s - a * s from funext hd]
    have hfd := hf.differentiable_deriv_two t
    change 0 ≤ deriv (deriv f - fun s => a * id s) t
    rw [(hfd.hasDerivAt.sub ((hasDerivAt_id t).const_mul a)).deriv, mul_one]
    have hh := hH (x + t • v) v
    change a ≤ _ at hh
    simpa only [f, hessian_line hW, sub_nonneg] using hh
  have hdiff : Differentiable ℝ (fun s => f s - q s) :=
    (hf.differentiable (by norm_num)).sub fun t => (hq t).differentiableAt
  have hddiff : Differentiable ℝ (deriv (fun s => f s - q s)) := by
    rw [show deriv (fun s => f s - q s) = fun s => deriv f s - a * s from funext hd]
    exact (hf.differentiable_deriv_two).sub (by fun_prop)
  have hconv := convexOn_univ_of_deriv2_nonneg hdiff hddiff hdd
  have hs := hconv.deriv_le_slope (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one (hdiff 0)
  rw [hd, slope_def_field] at hs
  have hf0 : deriv f 0 = fderiv ℝ W x v := by
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact (((hW.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt 0 hl).deriv.trans
      (by simp)
  simp only [hf0, mul_zero, sub_zero, div_one, f, q, zero_smul, one_smul,
    add_zero, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), a] at hs
  linarith only [hs]

omit [DecidableEq X] in
private theorem sq_norm_le_sum (v : X → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖v‖ ≤ Real.sqrt (∑ i, v i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith only [hn, norm_nonneg v, Real.sqrt_nonneg (∑ i, v i ^ 2), Real.sq_sqrt hs]

public theorem uniformlyConvexMinimizer : UniformlyConvex.minimizer.Stmt := by
  intro X _ _ W c hc hW hH
  have ht := tangent_lower hW hH
  have hcrit (x : X → ℝ) : (∀ y, W x ≤ W y) ↔ fderiv ℝ W x = 0 := by
    constructor
    · intro hx
      exact IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall hx)
    · intro hx y
      have hh := ht x (y - x)
      rw [hx, zero_apply, add_zero, add_sub_cancel] at hh
      exact (le_add_of_nonneg_right (by positivity)).trans hh
  refine ⟨?_, hcrit⟩
  let R := 2 * ‖fderiv ℝ W 0‖ / c
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : X → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hW.continuous.continuousOn
  have hxmin (y : X → ℝ) : W x ≤ W y := by
    by_cases hy : y ∈ Metric.closedBall (0 : X → ℝ) R
    · exact hx hy
    · have hRy : R ≤ ‖y‖ := by
        exact (show R < ‖y‖ by simpa [Metric.mem_closedBall] using hy).le
      have hopen : ‖fderiv ℝ W 0‖ ≤ c / 2 * ‖y‖ := by
        have h := (div_le_iff₀ hc).mp (show 2 * ‖fderiv ℝ W 0‖ / c ≤ ‖y‖ from hRy)
        linarith only [h]
      have hquad := mul_le_mul_of_nonneg_left (sq_norm_le_sum y) (show 0 ≤ c / 2 by positivity)
      have hmul := mul_le_mul_of_nonneg_right hopen (norm_nonneg y)
      have hlin := ContinuousLinearMap.le_opNorm (fderiv ℝ W 0) y
      rw [Real.norm_eq_abs] at hlin
      have hl := (neg_abs_le (fderiv ℝ W 0 y)).trans' (neg_le_neg hlin)
      have hb := ht 0 y
      rw [zero_add] at hb
      exact (hx (Metric.mem_closedBall_self hR)).trans (by nlinarith only [hb, hl, hquad, hmul])
  refine ⟨x, hxmin, fun y hy => ?_⟩
  have h := ht x (y - x)
  rw [(hcrit x).mp hxmin, zero_apply, add_zero, add_sub_cancel] at h
  have hq := sq_norm_le_sum (y - x)
  have hn : ‖y - x‖ = 0 := by
    by_contra hn
    have hp := mul_pos (show 0 < c / 2 by positivity) (sq_pos_of_ne_zero hn)
    have hle := mul_le_mul_of_nonneg_left hq (show 0 ≤ c / 2 by positivity)
    linarith only [hp, hle, h, hy x]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end Phi44.Proofs
