module

public import SigmaModel.Statements.Bg.Lattice.SumComparison
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Power and logarithmic sum comparisons

`PowerSumComparison` implements the integral comparison at L2699–L2706
and L3544–L3548. `LogSumComparison` bounds the logarithmic error at L2652–L2656
by a normalized power sum.
-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

open scoped Interval

private lemma power_tail_integral {q a d T : ℝ} (hq : 1 < q) (ha : 0 < a)
    (hd : 0 < d) (hT : 0 ≤ T) :
    (∫ x in (0 : ℝ)..T, (a + d * x) ^ (-q)) ≤ a ^ (1 - q) / (d * (q - 1)) := by
  have hab : a ≤ d * T + a := le_add_of_nonneg_left (mul_nonneg hd.le hT)
  have hz : 0 ∉ Set.uIcc a (d * T + a) := by
    rw [Set.uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have hq' : -q ≠ -1 := by linarith
  simp_rw [add_comm a (d * _)]
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x ^ (-q)) hd.ne',
    mul_zero, zero_add, smul_eq_mul, integral_rpow (Or.inr ⟨hq', hz⟩)]
  rw [show -q + 1 = 1 - q by ring]
  calc
    _ = (a ^ (1 - q) - (d * T + a) ^ (1 - q)) / (d * (q - 1)) := by
      field_simp [ne_of_gt (sub_pos.mpr hq), hd.ne', show 1 - q ≠ 0 by linarith]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (ha.le.trans hab) _)) (by positivity)

theorem PowerSumComparison.proof : PowerSumComparison.Stmt := by
  intro q a d hq ha hd N b hb
  let f := fun x : ℝ => (a + d * x) ^ (-q)
  have hle : (∑ i ∈ Finset.range N, b i ^ (-q)) ≤ ∑ i ∈ Finset.range N, f i := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hb i (Finset.mem_range.mp hi))
      (by linarith)
  refine hle.trans ?_
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ n =>
    have hf : AntitoneOn f (Set.Icc 0 (0 + (n : ℝ))) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg ha
        (mul_nonneg hd.le hx.1)) (by gcongr) (by linarith)
    have hi := hf.sum_le_integral
    simp only [zero_add] at hi
    rw [Finset.sum_range_succ', Nat.cast_zero]
    have hf0 : f 0 = a ^ (-q) := by simp [f]
    rw [hf0, add_comm (∑ k ∈ Finset.range n, f (↑(k + 1 : ℕ)))]
    exact add_le_add_right (hi.trans (power_tail_integral hq ha hd (Nat.cast_nonneg n))) _

private lemma log_pow_ratio (D : ℕ) {a t : ℝ} (ha : 0 < a)
    (hloga : 2 * (D + 1 : ℝ) ≤ Real.log a) (ht : 1 ≤ t) :
    Real.log (a * t) ^ D ≤ Real.log a ^ D * t ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hD : 0 < 2 * (D + 1 : ℝ) := by positivity
  have hlog : 0 < Real.log a := hD.trans_le hloga
  let r : ℝ := (2 * (D + 1 : ℝ))⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr hD.le
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hh : Real.log a + Real.log t ≤ Real.log a * t ^ r := by
    rw [Real.rpow_def_of_pos ht0]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log t * r)) hlog.le
    have hscale : (2 * (D + 1 : ℝ)) * r = 1 := mul_inv_cancel₀ hD.ne'
    have h' := mul_le_mul_of_nonneg_right hloga (mul_nonneg hlogt hr)
    calc
      _ ≤ Real.log a * (Real.log t * r + 1) := by
        rw [← mul_assoc, mul_right_comm, hscale, one_mul] at h'
        linarith only [h']
      _ ≤ _ := h
  rw [Real.log_mul ha.ne' ht0.ne']
  calc
    _ ≤ (Real.log a * t ^ r) ^ D := pow_le_pow_left₀ (add_nonneg hlog.le hlogt) hh _
    _ = Real.log a ^ D * t ^ (r * D) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ r) D, ← Real.rpow_mul ht0.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlog.le _)
      apply Real.rpow_le_rpow_of_exponent_le ht
      dsimp [r]
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hD).mpr
      linarith

private lemma log_weight_bound (D : ℕ) {a b : ℝ} (ha : 0 < a)
    (hloga : 2 * (D + 1 : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    Real.log b ^ D / b ^ 2 ≤
      (Real.log a ^ D / a ^ 2) * (b / a) ^ (-(3 / 2) : ℝ) := by
  let t := b / a
  have ht : 1 ≤ t := (le_div_iff₀ ha).mpr (by simpa)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hb : b = a * t := by dsimp [t]; field_simp
  change _ ≤ (Real.log a ^ D / a ^ 2) * t ^ (-(3 / 2) : ℝ)
  rw [hb]
  refine (div_le_div_of_nonneg_right (log_pow_ratio D ha hloga ht) (sq_nonneg _)).trans_eq ?_
  have hexp : t ^ (-(3 / 2) : ℝ) = t ^ (1 / 2 : ℝ) / t ^ (2 : ℕ) := by
    rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub ht0,
      Real.rpow_ofNat]
  rw [hexp, mul_pow]
  ring

theorem LogSumComparison.proof : LogSumComparison.Stmt := by
  intro D d hd
  let K : ℝ := 2 * (D + 1 : ℝ)
  have hK : 0 < K := by positivity
  refine ⟨Real.exp K, 1 + 2 / d, Real.one_lt_exp_iff.mpr hK, by positivity, ?_⟩
  intro a ha N b hb
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr hK).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hloga : K ≤ Real.log a := (Real.le_log_iff_exp_le ha0).mpr ha
  have hgrid (i : ℕ) (hi : i < N) : 1 + (d / a) * i ≤ b i / a := by
    apply (le_div_iff₀ ha0).mpr
    calc
      _ = a + d * i := by field_simp
      _ ≤ _ := hb i hi
  have hp := PowerSumComparison.proof (3 / 2) 1 (d / a) (by norm_num) zero_lt_one (div_pos hd ha0)
    N (fun i => b i / a) hgrid
  have hc : 0 ≤ Real.log a ^ D / a ^ 2 := by
    exact div_nonneg (pow_nonneg (Real.log_nonneg ha1.le) _) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range N, (Real.log a ^ D / a ^ 2) * (b i / a) ^ (-(3 / 2) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact log_weight_bound D ha0 hloga
        ((le_add_of_nonneg_right (by positivity : 0 ≤ d * (i : ℝ))).trans
          (hb i (Finset.mem_range.mp hi)))
    _ ≤ (Real.log a ^ D / a ^ 2) * (1 + 2 / d * a) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      simp only [Real.one_rpow] at hp
      refine hp.trans_eq ?_
      field_simp
      ring
    _ ≤ (1 + 2 / d) * Real.log a ^ D / a := by
      calc
        _ ≤ (Real.log a ^ D / a ^ 2) * (a + 2 / d * a) :=
          mul_le_mul_of_nonneg_left (add_le_add_left ha1.le _) hc
        _ = _ := by field_simp

end SigmaModel.Bg
