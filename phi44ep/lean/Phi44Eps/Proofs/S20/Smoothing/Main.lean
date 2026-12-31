module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Smoothing.Translation

/-!
# The operators on slowly varying functions

The two estimates at e.lower.smooth (paper line 8855) follow from Lemma 20.5
with decay order seven and the zero-sum first-moment estimate.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs

open LowerKernel _root_.Phi44Eps.Proofs.LowerSmoothing

private theorem smoothing_Xi_ge_two {B : LowerBlock} {c : ℝ} (hc : 0 < c)
    (hBc : B.cΞ = c) (hε : 0 < B.ε) (hεs : B.ε ≤ (2 : ℝ) ^ (-c⁻¹)) : 2 ≤ B.Ξ := by
  have h : ((2 : ℝ) ^ (-c⁻¹)) ^ (-c) = 2 := by
    rw [← Real.rpow_mul zero_le_two, neg_mul_neg, inv_mul_cancel₀ hc.ne', Real.rpow_one]
  rw [LowerBlock.Ξ, hBc]
  exact h.symm.le.trans (Real.rpow_le_rpow_of_nonpos hε hεs (by linarith))

private theorem smoothing_weight_bound {N : ℕ} [NeZero N] {r A : ℝ} (hr : 1 ≤ r)
    (hA : 0 ≤ A) (q : TorusField N)
    (hq : ∀ x, |q x| ≤ A * r ^ (-3 : ℝ) / (1 + torusNorm x / r) ^ (7 : ℕ)) :
    wsum r 1 q ≤ 64 * A := by
  have hr0 := one_pos.trans_le hr
  have h := wsum_le_of_abs_le hr 1 (f := q) (B := A * r ^ (-3 : ℝ))
    (mul_nonneg hA (Real.rpow_nonneg hr0.le _)) (fun x => by
      simpa only [wt, div_eq_mul_inv] using hq x)
  calc wsum r 1 q ≤ 64 * (A * r ^ (-3 : ℝ)) * r ^ 3 := h
    _ = 64 * A := by
      rw [Real.rpow_neg hr0.le, Real.rpow_ofNat]
      field_simp

private theorem smoothing_mass_le {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    (q : TorusField N) : ∑ x, |q x| ≤ wsum r 1 q := by
  unfold wsum
  exact sum_le_sum fun x _ => by
    rw [pow_one]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_wt hr x)

private theorem smoothing_moment_le {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 < r)
    (q : TorusField N) : ∑ x, |q x| * torusNorm x ≤ r * wsum r 1 q := by
  rw [wsum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [pow_one, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold wt
  rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
  linarith

private theorem smoothing_grad_bound (B : LowerBlock) {r : ℝ} (hr : 0 < r)
    (q v : B.Fld) (hq : ∑ x, q x = 0) :
    √(sqNorm (Matrix.circulant q *ᵥ v)) ≤ 3 * wsum r 1 q * (r * √(B.sqGrad v)) := by
  calc _ ≤ (∑ x, |q x| * torusNorm x) * (3 * √(B.sqGrad v)) := conv_grad_le B q v hq
    _ ≤ (r * wsum r 1 q) * (3 * √(B.sqGrad v)) :=
      mul_le_mul_of_nonneg_right (smoothing_moment_le hr q) (by positivity)
    _ = _ := by ring

/-- The display e.lower.smooth, with absolute exponent before `cΞ`. -/
theorem lowerSmoothing : Phi44Eps.LowerSmoothing.Stmt := by
  obtain ⟨C, hC, h⟩ := lowerKernels 7 0
  refine ⟨C + 9, by positivity, fun c hc => ?_⟩
  obtain ⟨εstar, hεstar, h⟩ := h c hc
  refine ⟨min εstar (2 ^ (-c⁻¹)), lt_min hεstar (Real.rpow_pos_of_pos two_pos _), ?_⟩
  intro B hBc hε hεs hlast hN s t hs hst ht v
  have hΞ := smoothing_Xi_ge_two hc.1 hBc hε (hεs.le.trans (min_le_right _ _))
  have hΞ0 : 0 < B.Ξ := by linarith
  have hr₀ : 0 < B.r₀ := pos_of_mul_pos_left (one_pos.trans_le hlast) (Real.exp_pos _).le
  have hrt : 1 ≤ B.len t := hlast.trans (len_anti hr₀ ht)
  have hrs : 0 < B.len s := B.len_pos hr₀ s
  obtain ⟨hpoint, hweighted, _, _, _, ⟨hf0, hk0, hu0, _, _⟩, _⟩ :=
    h B hBc hε (hεs.trans_le (min_le_left _ _)) hlast hN s t hs hst ht
  have hf : wsum (B.len t) 1 (B.fKer t) ≤ 64 * B.Ξ ^ C :=
    smoothing_weight_bound hrt (Real.rpow_nonneg hΞ0.le _) _ (fun x => by
      have hx := hpoint x
      have hgrad : 0 ≤ B.len t * B.gradAt (B.kKer t) x := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      linarith only [hx, abs_nonneg (B.kKer t x), hgrad])
  have hk : wsum (B.len t) 1 (B.kKer t) ≤ 64 * B.Ξ ^ C :=
    smoothing_weight_bound hrt (Real.rpow_nonneg hΞ0.le _) _ (fun x => by
      have hx := hpoint x
      have hgrad : 0 ≤ B.len t * B.gradAt (B.kKer t) x := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      linarith only [hx, abs_nonneg (B.fKer t x), hgrad])
  have hu : wsum (B.len s) 1 (B.op (B.symF t * B.symU s t)) ≤ B.Ξ ^ C * Real.exp (-(B.α * (t - s))) :=
    (wsum_mono_pow hrs (show 1 ≤ 7 by decide) _).trans hweighted
  have hlarge : 384 * B.Ξ ^ C ≤ B.Ξ ^ (C + 9) := by
    rw [Real.rpow_add hΞ0]
    have hp : (384 : ℝ) ≤ B.Ξ ^ (9 : ℝ) := by
      calc (384 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num [Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hΞ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hΞ0.le C)]
  have hbase : B.Ξ ^ C ≤ B.Ξ ^ (C + 9) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    linarith
  have hthree : 3 * B.Ξ ^ C ≤ B.Ξ ^ (C + 9) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 384) (Real.rpow_nonneg hΞ0.le C)).trans hlarge
  refine ⟨?_, ?_, ?_⟩
  · have Hf := (smoothing_grad_bound B (one_pos.trans_le hrt) _ v hf0).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity))
    have Hk := (smoothing_grad_bound B (one_pos.trans_le hrt) _ v hk0).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity))
    change √(sqNorm (Matrix.circulant (B.fKer t) *ᵥ v)) + √(sqNorm (Matrix.circulant (B.kKer t) *ᵥ v)) ≤ _
    calc _ ≤ _ := add_le_add Hf Hk
      _ = 384 * B.Ξ ^ C * (B.len t * √(B.sqGrad v)) := by ring
      _ ≤ _ := by
        rw [mul_assoc (B.Ξ ^ (C + 9))]
        exact mul_le_mul_of_nonneg_right hlarge (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  · change √(sqNorm (Matrix.circulant (B.op (B.symF t * B.symU s t)) *ᵥ v)) ≤ _
    refine (conv_norm_le _ v).trans ?_
    exact mul_le_mul_of_nonneg_right ((smoothing_mass_le hrs _).trans (hu.trans
      (mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg _)))) (Real.sqrt_nonneg _)
  · change √(sqNorm (Matrix.circulant (B.op (B.symF t * B.symU s t)) *ᵥ v)) ≤ _
    refine (smoothing_grad_bound B hrs _ v hu0).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc _ ≤ 3 * (B.Ξ ^ C * Real.exp (-(B.α * (t - s)))) := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = (3 * B.Ξ ^ C) * Real.exp (-(B.α * (t - s))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)

end Phi44Eps.Proofs
