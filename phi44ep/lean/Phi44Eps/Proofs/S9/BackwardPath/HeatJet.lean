module

public import Phi44Eps.Defs.S1112.ContinuumKernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The derivatives of the heat kernel of `ℝ³`

`|D^k k_u(v)| ≤ C u^{-3-k} e^{-|v|/u}` for `k ≤ 2`, for the kernel `k_u(v) = (4πu²)^{-3/2} e^{-|v|²/(4u²)}`. This is the smoothing by `Q_u` in the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3224 and 3240).
-/

public section

open scoped ContDiff

namespace Phi44Eps.Proofs.BackPath

/-- The derivatives of `e^{-|z|²/2}`. (From `Phi44Eps/Proofs/S10/Calculus/Gauss.lean`.) -/
private theorem jet_gauss (z : Space) (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2))) z‖ ≤ 2 * (1 + ‖z‖) ^ 2 * Real.exp (-(‖z‖ ^ 2 / 2)) := by
  let f : Space → ℝ := fun z => -(‖z‖ ^ 2 / 2)
  have hf : ContDiff ℝ 2 f := ((contDiff_id.norm_sq ℝ).div_const 2).neg
  have hd : fderiv ℝ f = fun x => (-(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)) x := by
    funext x
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).neg)
    have h' : HasFDerivAt f (-((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ x)))) x := by
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp only [f, Pi.neg_apply]
      ring
    rw [h'.fderiv]
    ext v
    simp
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hD (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k) : ‖iteratedFDeriv ℝ i f z‖ ≤ (1 + ‖z‖) ^ i := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hd]
      simp only [neg_apply, norm_neg, innerSL_apply_norm, pow_one]
      linarith
    · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hd, ContinuousLinearMap.fderiv, norm_neg]
      refine (norm_innerSL_le ℝ).trans ?_
      nlinarith only [hn0]
  have hE (i : ℕ) (_ : i ≤ k) : ‖iteratedFDeriv ℝ i Real.exp (f z)‖ ≤ Real.exp (f z) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := norm_iteratedFDeriv_comp_le (N := 2) Real.contDiff_exp hf (by exact_mod_cast hk) z hE hD
  refine h.trans ?_
  have h1 : (k.factorial : ℝ) ≤ 2 := by interval_cases k <;> simp [Nat.factorial]
  have h2 : (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_right₀ (by linarith) hk
  have h3 := Real.exp_pos (f z)
  calc _ ≤ 2 * Real.exp (f z) * (1 + ‖z‖) ^ 2 := by gcongr
    _ = _ := by ring

theorem contDiff_heat (u : ℝ) : ContDiff ℝ 2 (spaceHeatKernel u) := by
  unfold spaceHeatKernel
  exact contDiff_const.mul (((contDiff_id.norm_sq ℝ).div_const _).neg.exp)

/-- **The derivatives of the heat kernel.** -/
theorem jet_heat {u : ℝ} (hu : 0 < u) (v : Space) {k : ℕ} (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (spaceHeatKernel u) v‖ ≤ u⁻¹ ^ k * (4 * Real.exp 5 * (u ^ 3)⁻¹ * Real.exp (-(‖v‖ / u))) := by
  set a : ℝ := (√2 * u)⁻¹ with ha
  have h2 : 0 < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h23 : √2 ≤ 3 / 2 := by nlinarith
  have h21 : 1 ≤ √2 := by nlinarith
  have ha0 : 0 < a := by positivity
  set G : ℝ := (4 * Real.pi * u ^ 2) ^ (-(3 / 2) : ℝ) with hG
  have hG0 : 0 ≤ G := by positivity
  have hG1 : G ≤ (u ^ 3)⁻¹ := by
    have e1 : (u ^ 3)⁻¹ = (u ^ 2) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
      norm_num
    rw [e1]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    nlinarith [Real.pi_gt_three, sq_nonneg u]
  let g : Space → ℝ := fun z => Real.exp (-(‖z‖ ^ 2 / 2))
  have hg : ContDiff ℝ 2 g := (((contDiff_id.norm_sq ℝ).div_const 2).neg).exp
  have hna (v : Space) : ‖a • v‖ = ‖v‖ / (√2 * u) := by rw [norm_smul, Real.norm_of_nonneg ha0.le, ha, inv_mul_eq_div]
  have hK : spaceHeatKernel u = G • fun v => g (a • v) := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, g, hna, spaceHeatKernel, hG]
    congr 3
    rw [div_pow, mul_pow, h22]
    field_simp
    ring
  have hga : ContDiff ℝ 2 fun v : Space => g (a • v) := hg.comp (contDiff_id.const_smul a)
  rw [hK, iteratedFDeriv_const_smul_apply (hga.of_le (by exact_mod_cast hk)).contDiffAt, iteratedFDeriv_comp_const_smul a (hg.of_le (by exact_mod_cast hk)), norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hG0, Real.norm_of_nonneg ha0.le]
  have h3 := jet_gauss (a • v) k hk
  set s := ‖a • v‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hvs : ‖v‖ / u = √2 * s := by rw [hs, hna]; field_simp
  have h4 : 2 * (1 + s) ^ 2 * Real.exp (-(s ^ 2 / 2)) ≤ 4 * Real.exp 5 * Real.exp (-(‖v‖ / u)) := by
    have h5 : (1 + s) ^ 2 ≤ 2 * Real.exp (1 + s) := by linarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 1 + s)]
    calc _ ≤ 2 * (2 * Real.exp (1 + s)) * Real.exp (-(s ^ 2 / 2)) := by gcongr
      _ = 4 * Real.exp (1 + s + -(s ^ 2 / 2)) := by rw [Real.exp_add (1 + s)]; ring
      _ ≤ 4 * Real.exp (5 + -(‖v‖ / u)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          rw [hvs]
          nlinarith [sq_nonneg (s - 5 / 2), mul_le_mul_of_nonneg_right h23 hs0]
      _ = _ := by rw [Real.exp_add]; ring
  have h6 : a ^ k ≤ u⁻¹ ^ k := by
    refine pow_le_pow_left₀ ha0.le ?_ k
    exact inv_anti₀ hu (by nlinarith)
  calc _ ≤ (u ^ 3)⁻¹ * (u⁻¹ ^ k * (4 * Real.exp 5 * Real.exp (-(‖v‖ / u)))) := by
        refine mul_le_mul hG1 (mul_le_mul h6 (h3.trans h4) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.BackPath
