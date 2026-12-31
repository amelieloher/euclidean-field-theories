module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.Graphs.Graphs02

/-!
# YMFlow.Lib.Series.PK1

Library subject `Series`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compositions.Count`
- `YMFlow.M3.Proofs.Compositions.Weight`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open YMFlow

/-- **Counting** on the five spaces of labels. -/
theorem count_space (κ : JSpace) {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, ∀ x : Dir → ℝ,
    Summable (fun s => Real.exp (-(c * ‖x - (κ.sites b).pos s‖))) ∧
      ∑' s, Real.exp (-(c * ‖x - (κ.sites b).pos s‖)) ≤ K := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hfL : ∃ K : ℝ, ∀ x : Dir → ℝ, Summable (fun s => Real.exp (-(c * ‖x - (fineLinkSites b).pos s‖))) ∧
      ∑' s, Real.exp (-(c * ‖x - (fineLinkSites b).pos s‖)) ≤ K :=
    YMFlow.Lib.Graphs.count_of_inj _ YMFlow.Lib.Graphs.linkInj YMFlow.Lib.Graphs.linkInj_injective (r := (b : ℝ)⁻¹ * (1 / 2)) (by positivity)
      (fun e => by
        change (b : ℝ)⁻¹ • midpt e = _
        rw [YMFlow.Lib.Graphs.midpt_eq, smul_smul]) hc
  have hcL : ∃ K : ℝ, ∀ x : Dir → ℝ, Summable (fun s => Real.exp (-(c * ‖x - linkSites.pos s‖))) ∧
      ∑' s, Real.exp (-(c * ‖x - linkSites.pos s‖)) ≤ K :=
    YMFlow.Lib.Graphs.count_of_inj _ YMFlow.Lib.Graphs.linkInj YMFlow.Lib.Graphs.linkInj_injective (r := 1 / 2) (by norm_num) (fun e => YMFlow.Lib.Graphs.midpt_eq e) hc
  cases κ with
  | joint => exact YMFlow.Lib.Graphs.count_sum (jointLinkSites b).pos hfL hcL
  | fineL => exact hfL
  | coarseL => exact hcL
  | fineP =>
    exact YMFlow.Lib.Graphs.count_of_inj _ id Function.injective_id (r := (b : ℝ)⁻¹) (by positivity) (fun _ => rfl) hc
  | coarseP =>
    exact YMFlow.Lib.Graphs.count_of_inj _ id Function.injective_id (r := 1) one_pos (fun _ => (one_smul _ _).symm) hc

/-- The weight `W(v) = 1 + ‖v‖`. -/
def Wt (v : Dir → ℝ) : ℝ := 1 + ‖v‖

/-- The logarithm `L_R(v) = log R + log(2 + ‖v‖)`. -/
def LRw (R : ℝ) (v : Dir → ℝ) : ℝ := Real.log R + Real.log (2 + ‖v‖)

theorem one_le_Wt (v : Dir → ℝ) : 1 ≤ Wt v := by
  simp only [Wt]
  linarith [norm_nonneg v]

theorem Wt_pos (v : Dir → ℝ) : 0 < Wt v := lt_of_lt_of_le one_pos (one_le_Wt v)

theorem Wt_sub_le (w u : Dir → ℝ) : Wt (w - u) ≤ Wt w * Wt u := by
  simp only [Wt]
  have := norm_sub_le w u
  nlinarith [norm_nonneg w, norm_nonneg u]

theorem Wt_le_sub (w u : Dir → ℝ) : Wt w ≤ Wt (w - u) * Wt u := by
  have := Wt_sub_le (w - u) (-u)
  simpa [sub_neg_eq_add, Wt, norm_neg] using this

/-- **Peetre's inequality.** -/
theorem Wt_rpow_sub_le (e : ℝ) (w u : Dir → ℝ) : Wt (w - u) ^ e ≤ Wt w ^ e * Wt u ^ |e| := by
  have h0 := Wt_pos (w - u)
  have hw := Wt_pos w
  have hu := Wt_pos u
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he, ← Real.mul_rpow hw.le hu.le]
    exact Real.rpow_le_rpow h0.le (Wt_sub_le w u) he
  · rw [abs_of_neg he]
    have h1 : Wt w / Wt u ≤ Wt (w - u) := by
      rw [div_le_iff₀ hu]
      exact Wt_le_sub w u
    calc Wt (w - u) ^ e ≤ (Wt w / Wt u) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) h1 he.le
      _ = Wt w ^ e * Wt u ^ (-e) := by
        rw [Real.div_rpow hw.le hu.le, Real.rpow_neg hu.le, div_eq_mul_inv]

theorem Wt_rpow_pos (e : ℝ) (v : Dir → ℝ) : 0 < Wt v ^ e := Real.rpow_pos_of_pos (Wt_pos v) e

theorem one_le_log_four : 1 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem one_le_LRw {R : ℝ} (hR : 2 ≤ R) (v : Dir → ℝ) : 1 ≤ LRw R v := by
  simp only [LRw]
  have h1 : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have h2 : Real.log 2 ≤ Real.log (2 + ‖v‖) := Real.log_le_log (by norm_num) (by linarith [norm_nonneg v])
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith [one_le_log_four]

theorem LRw_pos {R : ℝ} (hR : 2 ≤ R) (v : Dir → ℝ) : 0 < LRw R v := lt_of_lt_of_le one_pos (one_le_LRw hR v)

theorem LRw_sub_le {R : ℝ} (hR : 2 ≤ R) (w u : Dir → ℝ) : LRw R (w - u) ≤ LRw R w * Wt u := by
  have hL := one_le_LRw hR w
  have h1 : 2 + ‖w - u‖ ≤ (2 + ‖w‖) * Wt u := by
    simp only [Wt]
    have := norm_sub_le w u
    nlinarith [norm_nonneg w, norm_nonneg u]
  have h2 : Real.log (2 + ‖w - u‖) ≤ Real.log (2 + ‖w‖) + Real.log (Wt u) := by
    rw [← Real.log_mul (by linarith [norm_nonneg w]) (Wt_pos u).ne']
    exact Real.log_le_log (by linarith [norm_nonneg (w - u)]) h1
  have h3 : Real.log (Wt u) ≤ Wt u - 1 := by
    have := Real.log_le_sub_one_of_pos (Wt_pos u)
    linarith
  simp only [LRw] at hL ⊢
  have hW := one_le_Wt u
  nlinarith

theorem LRw_rpow_sub_le {R : ℝ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 ≤ C) (w u : Dir → ℝ) :
    LRw R (w - u) ^ C ≤ LRw R w ^ C * Wt u ^ C := by
  rw [← Real.mul_rpow (LRw_pos hR w).le (Wt_pos u).le]
  exact Real.rpow_le_rpow (LRw_pos hR _).le (LRw_sub_le hR w u) hC

/-- **An exponential absorbs a power.** -/
theorem exp_absorb {c : ℝ} (hc : 0 < c) (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
    (1 + r) ^ M * Real.exp (-(c * r)) ≤ K * Real.exp (-(c / 2 * r)) := by
  set n : ℕ := ⌈M⌉₊
  refine ⟨n.factorial * (2 / c) ^ n * Real.exp (c / 2), by positivity, fun r hr => ?_⟩
  have h1 : (1 + r) ^ M ≤ (1 + r) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil M)
  have h2 : (c / 2 * (1 + r)) ^ n / n.factorial ≤ Real.exp (c / 2 * (1 + r)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have h3 : (1 + r) ^ n ≤ n.factorial * (2 / c) ^ n * Real.exp (c / 2 * (1 + r)) := by
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [div_le_iff₀ hf, mul_pow] at h2
    have e : (2 / c) ^ n * (c / 2) ^ n = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm 2 c, div_self (by positivity), one_pow]
    calc (1 + r) ^ n = (2 / c) ^ n * ((c / 2) ^ n * (1 + r) ^ n) := by rw [← mul_assoc, e, one_mul]
      _ ≤ (2 / c) ^ n * (Real.exp (c / 2 * (1 + r)) * n.factorial) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  calc (1 + r) ^ M * Real.exp (-(c * r)) ≤ (n.factorial * (2 / c) ^ n * Real.exp (c / 2 * (1 + r))) *
        Real.exp (-(c * r)) := mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_nonneg _)
    _ = n.factorial * (2 / c) ^ n * Real.exp (c / 2) * Real.exp (-(c / 2 * r)) := by
        have e : c / 2 * (1 + r) + -(c * r) = c / 2 + -(c / 2 * r) := by ring
        rw [mul_assoc, ← Real.exp_add, e, Real.exp_add]
        ring

/-- **Weighted counting.** -/
theorem count_weight (κ : JSpace) {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c) (M : ℝ) : ∃ K : ℝ, ∀ x : Dir → ℝ,
    Summable (fun s => Wt (x - (κ.sites b).pos s) ^ M * Real.exp (-(c * ‖x - (κ.sites b).pos s‖))) ∧
      ∑' s, Wt (x - (κ.sites b).pos s) ^ M * Real.exp (-(c * ‖x - (κ.sites b).pos s‖)) ≤ K := by
  obtain ⟨K1, hK1n, hK1⟩ := exp_absorb hc M
  obtain ⟨K2, hK2⟩ := count_space κ hb (c := c / 2) (by linarith)
  refine ⟨K1 * K2, fun x => ?_⟩
  have hle : ∀ s, Wt (x - (κ.sites b).pos s) ^ M * Real.exp (-(c * ‖x - (κ.sites b).pos s‖)) ≤
      K1 * Real.exp (-(c / 2 * ‖x - (κ.sites b).pos s‖)) := fun s => hK1 _ (norm_nonneg _)
  have hs := (hK2 x).1.mul_left K1
  have hs' := Summable.of_nonneg_of_le (fun s => mul_nonneg (Wt_rpow_pos M _).le (Real.exp_nonneg _)) hle hs
  refine ⟨hs', (Summable.tsum_le_tsum hle hs' hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hK2 x).2 hK1n

end YMFlow.Lib.Series
