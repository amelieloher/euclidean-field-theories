module

public import Phi44Eps.Proofs.S10.Calculus.Tests
public import Phi44Eps.Defs.S1112.ContinuumKernels
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The Gaussian functions `k^c` as test functions (paper, Lemma 10.6, lines 3554 and 3598)

`k(y - y') = ∫ k^c(y) k^c(y') dc`, and near a centre `b` the function `k^c` is `C (1 + |b - c|)^{-404}` times a unit test.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff Topology

namespace Phi44Eps.Proofs.KernelNorm

/-! ### The Gaussian functions -/

/-- `k^c(z) = (2π)^{-3/2} e^{-|z-c|²/2}` (line 3554). -/
@[expose] public def halfKernel (c z : Space) : ℝ := (2 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-(‖z - c‖ ^ 2 / 2))

/-- The weight `(1 + |z|)^{-404}` that replaces the exponential weight of line 3598. -/
@[irreducible] public def decay (z : Space) : ℝ := ((1 + ‖z‖) ^ 404)⁻¹

public theorem decay_eq (z : Space) : decay z = ((1 + ‖z‖) ^ 404)⁻¹ := by rw [decay]

public theorem decay_nonneg (z : Space) : 0 ≤ decay z := by unfold decay; positivity

public theorem contDiff_halfKernel (c : Space) : ContDiff ℝ 2 (halfKernel c) := by
  unfold halfKernel
  exact contDiff_const.mul ((((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2).neg.exp)

private theorem hasJet_gauss (z : Space) : HasJet (2 * (1 + ‖z‖) ^ 2 * Real.exp (-(‖z‖ ^ 2 / 2))) (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2))) z := by
  intro k hk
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

private theorem exists_gauss_le (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 1 + s ≤ 2 * (1 + t) → 2 * (1 + t) ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤ K * ((1 + s) ^ n)⁻¹ := by
  have hF : (0 : ℝ) < ((2 + n).factorial : ℝ) := by positivity
  refine ⟨2 * (((2 + n).factorial : ℝ) * Real.exp 2) * 2 ^ n, by positivity, fun s t hs ht hst => ?_⟩
  have hz : 0 < 1 + t := by positivity
  have hx : 0 < 1 + s := by positivity
  have h1 : (1 + t) ^ (2 + n) * Real.exp (-(t ^ 2 / 2)) ≤ ((2 + n).factorial : ℝ) * Real.exp 2 := by
    have := Real.pow_div_factorial_le_exp (1 + t) hz.le (2 + n)
    rw [div_le_iff₀ hF] at this
    calc _ ≤ (Real.exp (1 + t) * ((2 + n).factorial : ℝ)) * Real.exp (-(t ^ 2 / 2)) := by gcongr
      _ = ((2 + n).factorial : ℝ) * Real.exp (1 + t + -(t ^ 2 / 2)) := by rw [Real.exp_add (1 + t)]; ring
      _ ≤ ((2 + n).factorial : ℝ) * Real.exp 2 := by
        gcongr
        nlinarith only [sq_nonneg (t - 1)]
  have h3 : (1 + s) ^ n ≤ 2 ^ n * (1 + t) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx.le hst _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ 2 * (1 + t) ^ 2 * Real.exp (-(t ^ 2 / 2)) * (2 ^ n * (1 + t) ^ n) := by gcongr
    _ = 2 * ((1 + t) ^ (2 + n) * Real.exp (-(t ^ 2 / 2))) * 2 ^ n := by
      rw [pow_add]
      ring
    _ ≤ _ := by gcongr

/-- The Gaussian functions `k^c` near `b` have small derivatives if `b` is far from `c` (line 3598). -/
public theorem exists_isLoc_halfKernel {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c, IsLoc ψ (fun b => A * decay (b - c)) (halfKernel c) := by
  obtain ⟨K, hK, hle⟩ := exists_gauss_le 404
  let G : ℝ := (2 * Real.pi) ^ (-(3 / 2) : ℝ)
  have hG : 0 < G := Real.rpow_pos_of_pos (by positivity) _
  have key (x z : Space) (h : ‖z - x‖ ≤ 1) : 2 * (1 + ‖z‖) ^ 2 * Real.exp (-(‖z‖ ^ 2 / 2)) ≤ K * decay x := by
    rw [decay_eq]
    refine hle ‖x‖ ‖z‖ (norm_nonneg x) (norm_nonneg z) ?_
    have := norm_le_norm_add_norm_sub' x z
    rw [norm_sub_rev x z] at this
    linarith only [this, h, norm_nonneg z]
  have hP := hψ.pos
  refine ⟨4 * (G * K) * P, by positivity, fun c b => ?_⟩
  have hj := isLoc_of_hasJet hψ (contDiff_halfKernel c) (w := fun b => G * K * decay (b - c)) (fun b z hz => by
    have h1 : HasJet _ (fun y => (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2))) (y - c)) z := (hasJet_gauss (z - c)).comp_sub
    have h2 : ‖(z - c) - (b - c)‖ ≤ 1 := by rwa [sub_sub_sub_cancel_right]
    have h3 := key (b - c) (z - c) h2
    intro k hk
    have h4 : iteratedFDeriv ℝ k (halfKernel c) z = G • iteratedFDeriv ℝ k (fun y => (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2))) (y - c)) z := by
      have hs : ContDiff ℝ 2 fun y : Space => Real.exp (-(‖y - c‖ ^ 2 / 2)) := (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2).neg.exp
      exact iteratedFDeriv_const_smul_apply (a := G) (hs.of_le (by exact_mod_cast hk)).contDiffAt
    rw [h4, norm_smul, Real.norm_eq_abs, abs_of_pos hG, mul_assoc G K]
    exact mul_le_mul_of_nonneg_left ((h1 k hk).trans h3) hG.le) b
  have he : 4 * (G * K * decay (b - c)) * P = 4 * (G * K) * P * decay (b - c) := by ring
  simpa only [he] using hj

private theorem lintegral_pow_lt_top (m n : ℕ) (hn : n = m + 4) : ∫⁻ z : Space, ENNReal.ofReal ((1 + ‖z‖) ^ m * ((1 + ‖z‖) ^ n)⁻¹) < ⊤ := by
  subst hn
  have h : Integrable (fun z : Space => (1 + ‖z‖) ^ (-(4 : ℝ))) := integrable_one_add_norm (by simp; norm_num)
  refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) h.lintegral_lt_top
  have hz : 0 < 1 + ‖z‖ := by positivity
  rw [Real.rpow_neg hz.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add, mul_inv, mul_inv_cancel_left₀ (by positivity)]

/-- `∫ (1 + |z|)^400 (1 + |z|)^{-404} dz` is finite. -/
public theorem lintegral_decay_lt_top : ∫⁻ z : Space, ENNReal.ofReal ((1 + ‖z‖) ^ 400 * decay z) < ⊤ := by
  simp only [decay_eq]
  exact lintegral_pow_lt_top 400 404 rfl

/-- `k(y - y') = ∫ k^c(y) k^c(y') dc` (line 3554). -/
public theorem integral_halfKernel_mul (y y' : Space) : ∫ c, halfKernel c y * halfKernel c y' = spaceHeatKernel 1 (y - y') := by
  have h1 (c : Space) : halfKernel c y * halfKernel c y' =
      ((2 * Real.pi) ^ (-(3 / 2) : ℝ) * (2 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-(‖y - y'‖ ^ 2 / 4))) * Real.exp (-1 * ‖c - (2⁻¹ : ℝ) • (y + y')‖ ^ 2) := by
    have h2 : ‖y - c‖ ^ 2 / 2 + ‖y' - c‖ ^ 2 / 2 = ‖y - y'‖ ^ 2 / 4 + ‖c - (2⁻¹ : ℝ) • (y + y')‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have h3 : Real.exp (-(‖y - c‖ ^ 2 / 2)) * Real.exp (-(‖y' - c‖ ^ 2 / 2)) = Real.exp (-(‖y - y'‖ ^ 2 / 4)) * Real.exp (-1 * ‖c - (2⁻¹ : ℝ) • (y + y')‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith only [h2]
    unfold halfKernel
    linear_combination (2 * Real.pi) ^ (-(3 / 2) : ℝ) * (2 * Real.pi) ^ (-(3 / 2) : ℝ) * h3
  simp only [h1]
  rw [integral_const_mul, integral_sub_right_eq_self (fun c : Space => Real.exp (-1 * ‖c‖ ^ 2)), GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos]
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have h5 : (2 * Real.pi) ^ (-(3 / 2) : ℝ) * (2 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.pi ^ (3 / 2 : ℝ) = (4 * Real.pi) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), show 2 * Real.pi * (2 * Real.pi) = (4 * Real.pi) * Real.pi by ring, Real.mul_rpow (by positivity) hp.le,
      mul_assoc, ← Real.rpow_add hp]
    norm_num
  unfold spaceHeatKernel
  simp only [finrank_euclideanSpace, Fintype.card_fin, div_one, one_pow, mul_one, Nat.cast_ofNat]
  rw [← h5]
  ring

public theorem halfKernel_nonneg (c z : Space) : 0 ≤ halfKernel c z := by unfold halfKernel; positivity

public theorem halfKernel_le_one (c z : Space) : halfKernel c z ≤ 1 := by
  unfold halfKernel
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [Real.two_le_pi]) (by norm_num))).trans (Real.exp_le_one_iff.2 ?_)
  have := sq_nonneg ‖z - c‖
  linarith only [this]

public theorem continuous_halfKernel : Continuous fun p : Space × Space => halfKernel p.1 p.2 := by
  unfold halfKernel
  fun_prop

public theorem continuous_heatKernel : Continuous (spaceHeatKernel 1) := by
  unfold spaceHeatKernel
  fun_prop

public theorem heatKernel_pos (x : Space) : 0 < spaceHeatKernel 1 x := by
  unfold spaceHeatKernel
  have := Real.pi_pos
  positivity

public theorem heatKernel_le_one (x : Space) : spaceHeatKernel 1 x ≤ 1 := by
  unfold spaceHeatKernel
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [Real.two_le_pi]) (by norm_num))).trans (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ ‖x‖ ^ 2 / (4 * 1 ^ 2) := by positivity
  linarith only [this]

public theorem integrable_halfKernel_mul (y y' : Space) : Integrable fun c => halfKernel c y * halfKernel c y' := by
  by_contra h
  exact (heatKernel_pos (y - y')).ne' ((integral_halfKernel_mul y y').symm.trans (integral_undef h))

public theorem integrable_heatKernel : Integrable (spaceHeatKernel 1) := by
  have h : Integrable fun x : Space => Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
    by_contra h
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) (b := 1 / 4) (by norm_num)
    rw [integral_undef h] at h1
    exact (Real.rpow_pos_of_pos (by have := Real.pi_pos; positivity) _).ne h1
  refine (h.const_mul ((4 * Real.pi * 1 ^ 2) ^ (-(3 / 2) : ℝ))).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [spaceHeatKernel]
  congr 2
  ring

/-- `(1 + |z|)^400 (1 + |z|)^{-404}` in `[0,∞]`. -/
@[irreducible] public def tail (z : Space) : ENNReal := ENNReal.ofReal ((1 + ‖z‖) ^ 400 * decay z)

public theorem tail_eq (z : Space) : tail z = ENNReal.ofReal ((1 + ‖z‖) ^ 400) * ENNReal.ofReal (decay z) := by
  rw [tail, ENNReal.ofReal_mul (by positivity)]

public theorem decay_le_tail (z : Space) : ENNReal.ofReal (decay z) ≤ tail z := by
  rw [tail]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (decay_nonneg z) (one_le_pow₀ (by linarith only [norm_nonneg z])))

public theorem decay_le_one (z : Space) : ENNReal.ofReal (decay z) ≤ 1 := by
  rw [← ENNReal.ofReal_one, decay_eq]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [norm_nonneg z])))

public theorem measurable_decay : Measurable decay := by
  simp only [funext decay_eq]
  exact ((continuous_const.add continuous_norm).pow 404).measurable.inv

public theorem measurable_tail : Measurable tail := by
  simp only [funext tail_eq]
  exact ((continuous_const.add continuous_norm).pow 400).measurable.ennreal_ofReal.mul measurable_decay.ennreal_ofReal

/-- The integral of `tail`. -/
@[expose] public def tailMass : ENNReal := ∫⁻ z, tail z

public theorem tailMass_ne_top : tailMass ≠ ⊤ := by
  rw [tailMass]
  simp only [tail]
  exact lintegral_decay_lt_top.ne

public theorem lintegral_tail_sub_left (b : Space) : ∫⁻ c, tail (b - c) = tailMass := lintegral_sub_left_eq_self tail b

public theorem lintegral_tail_add (b c : Space) : ∫⁻ x, tail (b + x - c) = tailMass := by
  have h (x : Space) : b + x - c = x + (b - c) := by abel
  simp only [h]
  exact lintegral_add_right_eq_self tail (b - c)

end Phi44Eps.Proofs.KernelNorm
