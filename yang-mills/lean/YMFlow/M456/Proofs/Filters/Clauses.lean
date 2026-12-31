module

public import YMFlow.M456.Proofs.Filters.Kernel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# x.filters: the weighted sums and the tail (13:176-178)

For a kernel with weighted columns bounded by `M` (weight `exp(ν d)`): the weighted sum of `p(k)v` is at most
`(Σ|p_n|) max(1,M)^{deg p}` times that of `v`; the sum at `d ≥ r/2` with the weight `(1+d)^12` is at most
`T e^{-νr/4}` times the weighted sum; and the sums of a local `v`.
-/

public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.Filters

/-- `(1+x)^12 ≤ T e^{νx/2}`, `T = 12! (2/ν)^12 e^{ν/2}`. -/
def tailC (ν : ℝ) : ℝ := (Nat.factorial 12 : ℝ) * (2 / ν) ^ 12 * Real.exp (ν / 2)

theorem tailC_pos {ν : ℝ} (hν : 0 < ν) : 0 < tailC ν := by unfold tailC; positivity

theorem pow12_le {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 12 ≤ tailC ν * Real.exp (ν * x / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := ν / 2 * (1 + x)) (by positivity) 12
  have hf : (0 : ℝ) < Nat.factorial 12 := by positivity
  rw [div_le_iff₀ hf, mul_pow] at h
  have e : Real.exp (ν / 2 * (1 + x)) = Real.exp (ν / 2) * Real.exp (ν * x / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e] at h
  unfold tailC
  have h2 : (2 / ν) ^ 12 * (ν / 2) ^ 12 = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm 2 ν, div_self (by positivity), one_pow]
  have hp : 0 < (2 / ν) ^ 12 := by positivity
  calc (1 + x) ^ 12 = (2 / ν) ^ 12 * ((ν / 2) ^ 12 * (1 + x) ^ 12) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ (2 / ν) ^ 12 * (Real.exp (ν / 2) * Real.exp (ν * x / 2) * (Nat.factorial 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by ring

/-- The tail, pointwise. -/
theorem tail_pt {ν : ℝ} (hν : 0 < ν) {d x r : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    (if r / 2 ≤ d then ENNReal.ofReal ((1 + d) ^ 12 * x) else 0) ≤
      ENNReal.ofReal (tailC ν * Real.exp (-(ν / 4 * r))) * ENNReal.ofReal (Real.exp (ν * d) * x) := by
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (by have := tailC_pos hν; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pow12_le hν hd
    have h2 : Real.exp (ν * d / 2) ≤ Real.exp (-(ν / 4 * r)) * Real.exp (ν * d) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith
    calc (1 + d) ^ 12 * x ≤ tailC ν * Real.exp (ν * d / 2) * x := mul_le_mul_of_nonneg_right h1 hx
      _ ≤ tailC ν * (Real.exp (-(ν / 4 * r)) * Real.exp (ν * d)) * x := by
          gcongr; exact (tailC_pos hν).le
      _ = _ := by ring
  · exact bot_le

theorem tail_sum {I : Type} {ν : ℝ} (hν : 0 < ν) (d x : I → ℝ) (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) (r : ℝ) :
    ∑' i, (if r / 2 ≤ d i then ENNReal.ofReal ((1 + d i) ^ 12 * x i) else 0) ≤
      ENNReal.ofReal (tailC ν * Real.exp (-(ν / 4 * r))) * ∑' i, ENNReal.ofReal (Real.exp (ν * d i) * x i) := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i => tail_pt hν (hd i) (hx i)

/-! ## The weighted sums of a polynomial of a kernel -/

variable {I H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem coeff_sum_le (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M) {m : ℕ} (hdeg : p.natDegree ≤ m) :
    ∑ n ∈ p.support, ‖p.coeff n‖ₑ * ENNReal.ofReal M ^ n ≤
      ENNReal.ofReal ((∑ n ∈ p.support, |p.coeff n|) * max 1 M ^ m) := by
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm, ← ENNReal.ofReal_pow hM]
  gcongr
  calc M ^ n ≤ max 1 M ^ n := pow_le_pow_left₀ hM (le_max_right _ _) n
    _ ≤ max 1 M ^ m := pow_le_pow_right₀ (le_max_left _ _) ((le_natDegree_of_mem_supp n hn).trans hdeg)

/-- `Σ_i e^{ν d_i} ‖p(k)v_i‖ ≤ (Σ|p_n|) max(1,M)^m Σ_i e^{ν d_i} ‖v_i‖`. -/
theorem wsum_poly (k : I → I → ℝ) (ν : ℝ) (d : I → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i', ∑' i, ENNReal.ofReal (Real.exp (ν * d i)) * ‖k i i'‖ₑ ≤
      ENNReal.ofReal M * ENNReal.ofReal (Real.exp (ν * d i'))) (p : ℝ[X]) {m : ℕ} (hdeg : p.natDegree ≤ m)
    (v : I → H) :
    ∑' i, ENNReal.ofReal (Real.exp (ν * d i) * ‖polyApply p (kact k) v i‖) ≤
      ENNReal.ofReal ((∑ n ∈ p.support, |p.coeff n|) * max 1 M ^ m) *
        ∑' i, ENNReal.ofReal (Real.exp (ν * d i) * ‖v i‖) := by
  have e : ∀ x : H, ∀ i, ENNReal.ofReal (Real.exp (ν * d i) * ‖x‖) =
      ENNReal.ofReal (Real.exp (ν * d i)) * ‖x‖ₑ := fun x i => by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]
  simp only [e]
  exact (wsum_polyApply_le k _ _ hw p v).trans (by gcongr; exact coeff_sum_le p hM hdeg)

/-! ## Local data -/

omit [NormedSpace ℝ H] in
theorem wsum_local (ν : ℝ) (hν : 0 ≤ ν) (d : I → ℝ) (S₀ : Finset I) (v : I → H) (hv : ∀ i, i ∉ S₀ → v i = 0)
    {B : ℝ} (hvB : ∀ i, ‖v i‖ ≤ B) (hdB : ∀ i ∈ S₀, d i ≤ B) :
    ∑' i, ENNReal.ofReal (Real.exp (ν * d i) * ‖v i‖) ≤ ENNReal.ofReal (S₀.card * (Real.exp (ν * B) * B)) := by
  rw [tsum_eq_sum (s := S₀) fun i hi => by rw [hv i hi, norm_zero, mul_zero, ENNReal.ofReal_zero]]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i ∈ S₀, Real.exp (ν * d i) * ‖v i‖ ≤ ∑ _i ∈ S₀, Real.exp (ν * B) * B :=
        Finset.sum_le_sum fun i hi => mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdB i hi) hν))
          (hvB i) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

omit [NormedSpace ℝ H] in
theorem l2_local (S₀ : Finset I) (v : I → H) {B : ℝ} (hvB : ∀ i, ‖v i‖ ≤ B) :
    ∑ i ∈ S₀, ‖v i‖ ^ 2 ≤ S₀.card * B ^ 2 := by
  calc ∑ i ∈ S₀, ‖v i‖ ^ 2 ≤ ∑ _i ∈ S₀, B ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hvB i) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end YMFlow.M456.Proofs.Filters
