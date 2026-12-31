module

public import Phi44Eps.Proofs.S7.Bounds.Operations
public import Phi44Eps.Proofs.S7.Norms.Family
public import Phi44Eps.Proofs.S9.ZeroSource.CoshPoly
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sums with the weight `cosh_N(b x_k/R)`

Paper `paper/phi44eps.tex`, lines 2754–2768. The derivative in `R` of a sum with this weight, term by term, and the product inequality for convolutions with even kernels. The weights are functions of one
coordinate of one difference of two points; so the same lemmas serve for both bounds of (e.src.tree).
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ZeroSource

/-! ### The derivative in the length -/

section Derivative

variable {X : Type} {R : ℝ} {ω : X → ℝ} {E : ℝ → X → ℝ} {D s : X → ℝ}

private theorem hasDerivAt_inv_pow (hR : R ≠ 0) (k : ℕ) : HasDerivAt (fun r : ℝ => (r ^ k)⁻¹) (-(R⁻¹ * (k * (R ^ k)⁻¹))) R := by
  refine ((hasDerivAt_pow k R).inv (pow_ne_zero k hR)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]; field_simp; ring

private theorem coshN_div (N : ℕ) (r t : ℝ) : coshN N (t / r) = ∑ j ∈ range (N + 1), (r ^ (2 * j))⁻¹ * (t ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
  sum_congr rfl fun j _ => by rw [div_pow]; ring

private theorem hasDerivAt_coshN (hR : R ≠ 0) (N : ℕ) (t : ℝ) : HasDerivAt (fun r => coshN N (t / r)) (-(R⁻¹ * eulerN N (t / R))) R := by
  simp only [coshN_div]
  refine (HasDerivAt.fun_sum fun j (_ : j ∈ range (N + 1)) => (hasDerivAt_inv_pow hR (2 * j)).mul_const _).congr_deriv ?_
  rw [eulerN, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [div_pow]
  push_cast
  ring

/-- A sum with the weight `cosh_N(s(x)/r)` may be differentiated term by term. -/
theorem hasDerivAt_weighted (hR : R ≠ 0) (h : NormFlow.LipFamily R ω E) (hd : ∀ x, HasDerivAt (fun r => E r x) (D x) R) {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j)
    (hs : ∀ j x, |s x| ^ j ≤ A j * ω x) (N : ℕ) :
    (Summable fun x => E R x * coshN N (s x / R)) ∧ (Summable fun x => D x * coshN N (s x / R) - R⁻¹ * (E R x * eulerN N (s x / R))) ∧
      HasDerivAt (fun r => ∑' x, E r x * coshN N (s x / r)) (∑' x, (D x * coshN N (s x / R) - R⁻¹ * (E R x * eulerN N (s x / R)))) R := by
  have h1 (j : ℕ) : NormFlow.LipFamily R (fun _ => (1 : ℝ)) fun r x => E r x * (s x ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    obtain ⟨M, hM, h⟩ := h
    refine ⟨fun x => A (2 * j) * M x, hM.mul_left _, h.mono fun r h x => ?_⟩
    have h2 : |s x ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤ A (2 * j) * ω x := by
      rw [abs_div, abs_pow, Nat.abs_cast]
      refine (div_le_self (pow_nonneg (abs_nonneg _) _) ?_).trans (hs _ x)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    constructor
    · rw [mul_one, abs_mul]
      calc _ ≤ |E r x| * (A (2 * j) * ω x) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = A (2 * j) * (|E r x| * ω x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h x).1 (hA _)
    · rw [mul_one, ← sub_mul, abs_mul]
      calc _ ≤ |E r x - E R x| * (A (2 * j) * ω x) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = A (2 * j) * (|E r x - E R x| * ω x) := by ring
        _ ≤ A (2 * j) * (|r - R| * M x) := mul_le_mul_of_nonneg_left (h x).2 (hA _)
        _ = _ := by ring
  have h2 := NormFlow.LipFamily.sum (range (N + 1)) (fun _ => zero_le_one) fun j _ =>
    (h1 j).smul (fun _ => zero_le_one) (hasDerivAt_inv_pow hR (2 * j)).differentiableAt
  have h3 : (fun r x => ∑ j ∈ range (N + 1), (r ^ (2 * j))⁻¹ * (E r x * (s x ^ (2 * j) / ((2 * j).factorial : ℝ)))) = fun r x => E r x * coshN N (s x / r) := by
    funext r x
    rw [coshN_div, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h3] at h2
  have h4 := Present.hasDerivAt_pairing h2 (fun x => (hd x).mul (hasDerivAt_coshN hR N (s x))) (F := fun _ => 1) (C := 1) (fun x => by simp) zero_le_one
  simp only [mul_one] at h4
  have h5 (x : X) : D x * coshN N (s x / R) + E R x * -(R⁻¹ * eulerN N (s x / R)) = D x * coshN N (s x / R) - R⁻¹ * (E R x * eulerN N (s x / R)) := by ring
  simp only [h5] at h4
  exact h4

end Derivative

/-! ### Even kernels -/

/-- `∑ₓ p(x) cosh_N(τ x_k)` in `[0,∞]`. -/
@[expose] noncomputable def tilt (N : ℕ) (τ : ℝ) (k : Fin 3) (p : Site → ℝ) : ℝ≥0∞ := ∑' x : Site, ENNReal.ofReal (p x) * ENNReal.ofReal (coshN N (τ * (x k : ℝ)))

variable {N : ℕ} {τ : ℝ} {k : Fin 3} {p q : Site → ℝ}

theorem one_le_tilt (hp : ∀ x, 0 ≤ p x) (h1 : HasSum p 1) : 1 ≤ tilt N τ k p := by
  calc (1 : ℝ≥0∞) = ∑' x, ENNReal.ofReal (p x) := by rw [← ENNReal.ofReal_tsum_of_nonneg hp h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (one_le_coshN _ _))

/-- A displacement by an even kernel multiplies the weight at most by the weighted mass of the kernel (line 2761). -/
theorem tsum_shift_le (hq : ∀ x, q (-x) = q x) (s : ℝ) :
    ∑' v : Site, ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N (s + τ * (v k : ℝ))) ≤ ENNReal.ofReal (coshN N s) * tilt N τ k q := by
  have h1 : ∑' v : Site, ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N (s + τ * (v k : ℝ))) = ∑' v : Site, ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N (s - τ * (v k : ℝ))) := by
    rw [← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun v => ?_
    rw [Equiv.neg_apply, hq]
    congr 3
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  have h2 : 2 * ∑' v : Site, ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N (s + τ * (v k : ℝ))) ≤ 2 * (ENNReal.ofReal (coshN N s) * tilt N τ k q) := by
    calc _ = ∑' v : Site, ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N (s + τ * (v k : ℝ)) + coshN N (s - τ * (v k : ℝ))) := by
          rw [two_mul]
          nth_rw 2 [h1]
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun v => by rw [ENNReal.ofReal_add (coshN_nonneg _ _) (coshN_nonneg _ _), mul_add]
      _ ≤ ∑' v : Site, 2 * (ENNReal.ofReal (coshN N s) * (ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N (τ * (v k : ℝ))))) := by
          refine ENNReal.tsum_le_tsum fun v => ?_
          refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (coshN_add_add_sub_le N s (τ * (v k : ℝ))))).trans_eq ?_
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (coshN_nonneg _ _), ENNReal.ofReal_ofNat]
          ring
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tilt]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- The weighted mass of a convolution. -/
theorem tilt_conv_le (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) (hq : ∀ x, q (-x) = q x) : tilt N τ k (siteConv p q) ≤ tilt N τ k p * tilt N τ k q := by
  calc _ ≤ ∑' x, (∑' y, ENNReal.ofReal (p y) * ENNReal.ofReal (q (x - y))) * ENNReal.ofReal (coshN N (τ * (x k : ℝ))) :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul' (Present.ofReal_siteConv_le hp0 hq0 x) le_rfl
    _ = ∑' y, ENNReal.ofReal (p y) * ∑' z, ENNReal.ofReal (q z) * ENNReal.ofReal (coshN N (τ * (y k : ℝ) + τ * (z k : ℝ))) := by
        rw [Present.tsum_conv (fun y => ENNReal.ofReal (p y)) (fun z => ENNReal.ofReal (q z)) fun x => ENNReal.ofReal (coshN N (τ * (x k : ℝ)))]
        refine tsum_congr fun y => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun z => ?_
        rw [mul_assoc, Pi.add_apply, Int.cast_add, mul_add]
    _ ≤ ∑' y, ENNReal.ofReal (p y) * (ENNReal.ofReal (coshN N (τ * (y k : ℝ))) * tilt N τ k q) := ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (tsum_shift_le hq _)
    _ = _ := by rw [tilt.eq_def N τ k p, ← ENNReal.tsum_mul_right]; exact tsum_congr fun y => (mul_assoc _ _ _).symm

/-- The kernel `K_R` with the weight of the rate `b/R`: the excess over one is at most `4b²` (line 2766). -/
theorem tilt_kernel_le {R b : ℝ} (hR : 1 ≤ R) (hb : 0 ≤ b) (hb1 : b ≤ 1 / 2) : tilt N (b / R) k (smoothingKernel R) ≤ ENNReal.ofReal (1 + 4 * b ^ 2) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  set t := b / R with ht
  have ht0 : 0 ≤ t := div_nonneg hb hR0.le
  have ht1 : t ≤ 1 := (div_le_self hb hR).trans (hb1.trans (by norm_num))
  have hK := FlowRunning.smoothingKernel_nonneg R
  have hrate (σ : ℝ) (hσ : σ = t ∨ σ = -t) : R ^ 2 * Cutoff.expRate (Pi.single k σ) ≤ 2 * b ^ 2 := by
    have h1 : Cutoff.expRate (Pi.single k σ) = 2 * (Real.cosh t - 1) := by
      rw [Cutoff.expRate, sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp), Pi.single_eq_same]
      rcases hσ with rfl | rfl <;> simp [Real.cosh_neg]
    have h2 := Real.cosh_le_exp_half_sq t
    have h3 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    have h4 := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := t ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith))
    rw [abs_of_nonneg (by positivity)] at h4
    have h5 : R ^ 2 * t ^ 2 = b ^ 2 := by rw [ht]; field_simp
    rw [h1]
    calc _ ≤ R ^ 2 * (2 * t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
      _ = _ := by linarith
  have hw (σ : ℝ) (x : Site) : Cutoff.expWeight (Pi.single k σ) x = Real.exp (σ * (x k : ℝ)) := by
    rw [Cutoff.expWeight, sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp), Pi.single_eq_same]
  have hs := (Cutoff.hasSum_heatKernel_mul_expWeight (sq_nonneg R) (Pi.single k t)).add (Cutoff.hasSum_heatKernel_mul_expWeight (sq_nonneg R) (Pi.single k (-t)))
  have hs2 := hs.mul_left (1 / 2)
  have hterm (x : Site) : ENNReal.ofReal (smoothingKernel R x) * ENNReal.ofReal (coshN N (t * (x k : ℝ))) ≤
      ENNReal.ofReal (1 / 2 * (heatKernel (R ^ 2) x * Cutoff.expWeight (Pi.single k t) x + heatKernel (R ^ 2) x * Cutoff.expWeight (Pi.single k (-t)) x)) := by
    rw [← ENNReal.ofReal_mul (hK x)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (coshN_le_cosh _ _) (hK x)).trans_eq ?_)
    rw [hw, hw, Real.cosh_eq, smoothingKernel, neg_mul]
    ring
  have h0 (x : Site) : 0 ≤ 1 / 2 * (heatKernel (R ^ 2) x * Cutoff.expWeight (Pi.single k t) x + heatKernel (R ^ 2) x * Cutoff.expWeight (Pi.single k (-t)) x) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (hK x) (Cutoff.expWeight_nonneg _ _)) (mul_nonneg (hK x) (Cutoff.expWeight_nonneg _ _)))
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs2.summable, hs2.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.exp_le_exp.2 (hrate t (Or.inl rfl))
  have h2 := Real.exp_le_exp.2 (hrate (-t) (Or.inr rfl))
  have hb2 : b ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hb hb1 2
  have h3 := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := 2 * b ^ 2) (by rw [abs_of_nonneg (by positivity)]; linarith))
  rw [abs_of_nonneg (by positivity)] at h3
  linarith

/-! ### A jump of one point of a configuration -/

section Jump

variable {ι : Type} [DecidableEq ι] [Nontrivial ι]

/-- The weighted sum of a family of weights. -/
@[expose] noncomputable def pairTilt (N : ℕ) (τ : ℝ) (k : Fin 3) (w : (ι → Site) → ℝ) (i₀ i j : ι) : ℝ≥0∞ :=
  ∑' x : Present.Pin i₀, ENNReal.ofReal (w x.1) * ENNReal.ofReal (coshN N (τ * ((x.1 i k : ℝ) - x.1 j k)))

omit [DecidableEq ι] [Nontrivial ι] in
theorem pairTilt_move {w : (ι → Site) → ℝ} (hw : Present.Shift w) (i₀ i₁ i j : ι) : pairTilt N τ k w i₀ i j = pairTilt N τ k w i₁ i j :=
  Present.tsum_pinMove (F := fun x : ι → Site => ENNReal.ofReal (w x) * ENNReal.ofReal (coshN N (τ * ((x i k : ℝ) - x j k))))
    (fun x c => by simp only [hw x c, Pi.add_apply, Int.cast_add, add_sub_add_right_eq_sub]) i₀ i₁

theorem pairTilt_jump_le {w : (ι → Site) → ℝ} (hq0 : ∀ v, 0 ≤ q v) (hq : ∀ v, q (-v) = q v) (hq1 : HasSum q 1) (hw : ∀ x, 0 ≤ w x) (hs : Present.Shift w) (l i₀ i j : ι) :
    pairTilt N τ k (jumpShape q l w) i₀ i j ≤ tilt N τ k q * pairTilt N τ k w i₀ i j := by
  obtain ⟨i₁, hi⟩ := exists_ne l
  rw [pairTilt_move (Present.shift_jumpShape hs l) i₀ i₁, pairTilt_move hs i₀ i₁]
  refine (Present.tsum_jump_le hq0 hw (fun x => ENNReal.ofReal (coshN N (τ * ((x i k : ℝ) - x j k)))) hi).trans ?_
  rw [pairTilt, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  set s := τ * ((x.1 i k : ℝ) - x.1 j k) with hsdef
  have hone : ∑' v : Site, ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N s) ≤ ENNReal.ofReal (coshN N s) * tilt N τ k q := by
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hq0 hq1.summable, hq1.tsum_eq, ENNReal.ofReal_one, one_mul]
    exact le_mul_of_one_le_right' (one_le_tilt hq0 hq1)
  have hmain : ∑' v : Site, ENNReal.ofReal (q v) * ENNReal.ofReal (coshN N (τ * ((Function.update x.1 l (x.1 l + v) i k : ℝ) - Function.update x.1 l (x.1 l + v) j k))) ≤
      ENNReal.ofReal (coshN N s) * tilt N τ k q := by
    by_cases h1 : i = l <;> by_cases h2 : j = l
    · subst h1 h2
      simpa only [Function.update_self, sub_self, hsdef] using hone
    · subst h1
      refine le_of_eq_of_le (tsum_congr fun v => ?_) (tsum_shift_le hq s)
      rw [Function.update_self, Function.update_of_ne h2, Pi.add_apply, Int.cast_add, hsdef]
      congr 3
      ring
    · subst h2
      rw [← (Equiv.neg Site).tsum_eq]
      refine le_of_eq_of_le (tsum_congr fun v => ?_) (tsum_shift_le hq s)
      rw [Equiv.neg_apply, hq, Function.update_self, Function.update_of_ne h1, Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg, hsdef]
      congr 3
      ring
    · simpa only [Function.update_of_ne h1, Function.update_of_ne h2] using hone
  simp only [mul_assoc (ENNReal.ofReal (w x.1))]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl hmain).trans_eq ?_
  ring

end Jump

end Phi44Eps.Proofs.ZeroSource
