module

public import Phi44Eps.Statements.S20.DerivativeStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Kernels.Levels

/-!
# The sum of `l_0`

Paper `paper/phi44eps.tex`, lines 9220, 9300, 9322. The kernel `l_0(x) = r_0⁻³ (1+|x|/r_0)^{-3-α}` has a bounded sum, also with the weight `1+|x|/r_0`, since `α ≥ 3/2`. On each axis the exponent `7/6` is used (`sum_rpow_le`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerStep

open LowerKernel

variable {N : ℕ}

private theorem step_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (b - a) * b ^ (-(7 / 6) : ℝ) ≤ 6 * (a ^ (-(1 / 6) : ℝ) - b ^ (-(1 / 6) : ℝ)) := by
  have hb := ha.trans_le hab
  set p := a ^ (1 / 6 : ℝ) with hp
  set q := b ^ (1 / 6 : ℝ) with hq
  have hp0 : 0 < p := Real.rpow_pos_of_pos ha _
  have hq0 : 0 < q := Real.rpow_pos_of_pos hb _
  have hpq : p ≤ q := Real.rpow_le_rpow ha.le hab (by norm_num)
  have e1 : a = p ^ 6 := by rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have e2 : b = q ^ 6 := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have e3 : b ^ (-(7 / 6) : ℝ) = (q ^ 7)⁻¹ := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_neg hb.le]; norm_num
  have e4 : a ^ (-(1 / 6) : ℝ) = p⁻¹ := by rw [hp, Real.rpow_neg ha.le]
  have e5 : b ^ (-(1 / 6) : ℝ) = q⁻¹ := by rw [hq, Real.rpow_neg hb.le]
  rw [e3, e4, e5, inv_sub_inv hp0.ne' hq0.ne', ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), e1, e2]
  have h1 : q ^ 6 - p ^ 6 ≤ 6 * q ^ 5 * (q - p) := by
    have h2 : q ^ 6 - p ^ 6 = (q - p) * (q ^ 5 + q ^ 4 * p + q ^ 3 * p ^ 2 + q ^ 2 * p ^ 3 + q * p ^ 4 + p ^ 5) := by ring
    have h3 : q ^ 5 + q ^ 4 * p + q ^ 3 * p ^ 2 + q ^ 2 * p ^ 3 + q * p ^ 4 + p ^ 5 ≤ q ^ 5 + q ^ 4 * q + q ^ 3 * q ^ 2 + q ^ 2 * q ^ 3 + q * q ^ 4 + q ^ 5 := by gcongr
    rw [h2]
    calc _ ≤ (q - p) * (q ^ 5 + q ^ 4 * q + q ^ 3 * q ^ 2 + q ^ 2 * q ^ 3 + q * q ^ 4 + q ^ 5) := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hpq)
      _ = _ := by ring
  have h4 : 0 ≤ 6 * q ^ 5 * (q - p) := mul_nonneg (by positivity) (sub_nonneg.2 hpq)
  calc _ ≤ 6 * q ^ 5 * (q - p) * (q * q) := mul_le_mul h1 (mul_le_mul_of_nonneg_right hpq hq0.le) (by positivity) h4
    _ = _ := by ring

private theorem sum_range_rpow_le {r : ℝ} (hr : 1 ≤ r) (K : ℕ) : ∑ m ∈ range (K + 1), (1 + (m : ℝ) / r) ^ (-(7 / 6) : ℝ) ≤ 1 + 6 * r - 6 * r * (1 + (K : ℝ) / r) ^ (-(1 / 6) : ℝ) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have h := step_le (a := 1 + (K : ℝ) / r) (b := 1 + ((K + 1 : ℕ) : ℝ) / r) (by positivity) (by push_cast; gcongr; linarith)
    have e : 1 + ((K + 1 : ℕ) : ℝ) / r - (1 + (K : ℝ) / r) = r⁻¹ := by push_cast; field_simp; ring
    rw [e, inv_mul_le_iff₀ hr0] at h
    linarith

private theorem sum_int_le {r : ℝ} (hr : 1 ≤ r) (s : Finset ℤ) (hs : Set.InjOn Int.natAbs (s : Set ℤ)) : ∑ n ∈ s, (1 + |(n : ℝ)| / r) ^ (-(7 / 6) : ℝ) ≤ 7 * r := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : ∑ n ∈ s, (1 + |(n : ℝ)| / r) ^ (-(7 / 6) : ℝ) = ∑ m ∈ s.image Int.natAbs, (1 + (m : ℝ) / r) ^ (-(7 / 6) : ℝ) := by
    rw [sum_image hs]
    exact sum_congr rfl fun n _ => by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 : s.image Int.natAbs ⊆ range ((s.image Int.natAbs).sup id + 1) := fun m hm => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hm))
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => by positivity).trans ((sum_range_rpow_le hr _).trans ?_)
  have : 0 ≤ 6 * r * (1 + (((s.image Int.natAbs).sup id : ℕ) : ℝ) / r) ^ (-(1 / 6) : ℝ) := by positivity
  linarith

private theorem sum_line_le [NeZero N] {r : ℝ} (hr : 1 ≤ r) : ∑ a : ZMod N, (1 + |((-(-a).valMinAbs : ℤ) : ℝ)| / r) ^ (-(7 / 6) : ℝ) ≤ 14 * r := by
  classical
  have hinj : Function.Injective fun a : ZMod N => -(-a).valMinAbs := fun a b h => neg_injective (ZMod.valMinAbs_inj.mp (neg_injective h))
  have h1 : ∑ a : ZMod N, (1 + |((-(-a).valMinAbs : ℤ) : ℝ)| / r) ^ (-(7 / 6) : ℝ) = ∑ n ∈ univ.image (fun a : ZMod N => -(-a).valMinAbs), (1 + |(n : ℝ)| / r) ^ (-(7 / 6) : ℝ) :=
    (sum_image (f := fun n : ℤ => (1 + |(n : ℝ)| / r) ^ (-(7 / 6) : ℝ)) hinj.injOn).symm
  rw [h1, ← sum_filter_add_sum_filter_not _ (fun n : ℤ => 0 ≤ n)]
  have h2 := sum_int_le hr ((univ.image (fun a : ZMod N => -(-a).valMinAbs)).filter fun n : ℤ => 0 ≤ n) fun a ha b hb h => by
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  have h3 := sum_int_le hr ((univ.image (fun a : ZMod N => -(-a).valMinAbs)).filter fun n : ℤ => ¬ 0 ≤ n) fun a ha b hb h => by
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  linarith

/-- For `r ≥ 1` and `s ≥ 7/2` the sum of `(1+|x|/r)^{-s}` over the torus is at most `14³ r³`. -/
theorem sum_rpow_le [NeZero N] {r s : ℝ} (hr : 1 ≤ r) (hs : 7 / 2 ≤ s) : ∑ x : TorusSite N, wt r x ^ (-s) ≤ 2744 * r ^ 3 := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 (x : TorusSite N) : wt r x ^ (-s) ≤ ∏ i, (1 + |((-(-x i).valMinAbs : ℤ) : ℝ)| / r) ^ (-(7 / 6) : ℝ) := by
    have hw := one_le_wt hr0 x
    have h2 : ∏ _i : Fin 3, wt r x ^ (-(7 / 6) : ℝ) = wt r x ^ (-(7 / 2) : ℝ) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    refine (Real.rpow_le_rpow_of_exponent_le hw (by linarith : -s ≤ -(7 / 2))).trans (h2.symm.trans_le ?_)
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have := abs_torusRep_le x i
    unfold wt
    gcongr
    exact this
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  have h2 := Finset.prod_univ_sum (fun _ : Fin 3 => (univ : Finset (ZMod N))) fun _ a => (1 + |((-(-a).valMinAbs : ℤ) : ℝ)| / r) ^ (-(7 / 6) : ℝ)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, prod_const, card_univ, Fintype.card_fin]
  calc _ ≤ (14 * r) ^ 3 := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_line_le hr) 3
    _ = _ := by ring

variable {B : LowerBlock}

theorem lZero_nonneg (hr : 0 < B.r₀) (x : TorusSite B.N) : 0 ≤ B.lZero x := mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (wt_pos hr x).le _)

/-- `∑ₓ l_0(x) (1+|x|/r_0) ≤ C`. -/
theorem sum_lZero_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 1 ≤ B.r₀) : ∑ x, B.lZero x * wt B.r₀ x ≤ 2744 := by
  have hr0 : 0 < B.r₀ := one_pos.trans_le hr
  have h (x : TorusSite B.N) : B.lZero x * wt B.r₀ x = (B.r₀ ^ 3)⁻¹ * wt B.r₀ x ^ (-(2 + B.α)) := by
    have hw := wt_pos hr0 x
    change B.r₀ ^ (-3 : ℝ) * wt B.r₀ x ^ (-3 - B.α) * wt B.r₀ x = _
    rw [mul_assoc, ← Real.rpow_add_one hw.ne', Real.rpow_neg hr0.le, show (-3 - B.α + 1) = -(2 + B.α) by ring]
    norm_cast
  simp only [h, ← mul_sum]
  have h2 := sum_rpow_le (N := B.N) hr (s := 2 + B.α) (by linarith [(alpha_bounds hε hε1).1])
  calc _ ≤ (B.r₀ ^ 3)⁻¹ * (2744 * B.r₀ ^ 3) := by gcongr
    _ = _ := by field_simp

/-- `l_0 ≤ r_0⁻³`. -/
theorem lZero_le (hε : 0 < B.ε) (hr : 0 < B.r₀) (x : TorusSite B.N) : B.lZero x ≤ (B.r₀ ^ 3)⁻¹ := by
  have h1 : wt B.r₀ x ^ (-3 - B.α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_wt hr x) (by unfold LowerBlock.α alphaExp; linarith)
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [mul_one, Real.rpow_neg hr.le]
  norm_cast

/-- The change of the variable `y ↦ x - y`. -/
theorem sum_sub_left (f : B.Fld) (x : TorusSite B.N) : ∑ y, f (x - y) = ∑ y, f y := (Equiv.subLeft x).sum_comp f

theorem sum_sub_right (f : B.Fld) (y : TorusSite B.N) : ∑ x, f (x - y) = ∑ x, f x := (Equiv.subRight y).sum_comp f

/-- The Cauchy–Schwarz inequality `(∑ a b)² ≤ (∑ b) (∑ a² b)` with a kernel `b ≥ 0`. -/
theorem sq_sum_le {ι : Type*} (s : Finset ι) (a b f : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) (hf : ∀ i ∈ s, |f i| ≤ |a i| * b i) : (∑ i ∈ s, f i) ^ 2 ≤ (∑ i ∈ s, b i) * ∑ i ∈ s, a i ^ 2 * b i := by
  have h1 : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, √(b i) * (|a i| * √(b i)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (hf i hi).trans_eq ?_)
    rw [mul_left_comm, Real.mul_self_sqrt (hb i hi)]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ((sum_mul_sq_le_sq_mul_sq s _ _).trans_eq ?_)
  congr 1
  · exact sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
  · exact sum_congr rfl fun i hi => by rw [mul_pow, sq_abs, Real.sq_sqrt (hb i hi)]

end Phi44Eps.Proofs.LowerStep
