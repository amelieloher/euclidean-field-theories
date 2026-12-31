module

public import Mathlib.Data.Nat.Dist
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform geometric bounds used to choose the window threshold and candidate spacing. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.GoodScalesProof

@[expose] public def threshold (V κ : ℝ) (d : ℕ) : ℝ := V * (8 : ℝ) ^ (κ * d)

public theorem threshold_mono {V κ : ℝ} (hV : 0 ≤ V) (hκ : 0 ≤ κ) :
    Monotone (threshold V κ) :=
  fun _ _ hab => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hκ)) hV

public theorem threshold_zero (V κ : ℝ) : threshold V κ 0 = V := by
  simp only [threshold, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]

public theorem choose_threshold {C c κ : ℝ} (hC : 0 < C) (hc : 0 < c) (hκ : 0 < κ) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ d : ℕ,
      1 ≤ threshold V κ d ∧
      C * Real.exp (-(threshold V κ d ^ c)) ≤ (1/8 : ℝ) * Real.exp (-4*d) := by
  let a := Real.log 8 * κ * c
  have ha : 0 < a := mul_pos (mul_pos (Real.log_pos (by norm_num)) hκ) hc
  let B := max 1 (max (8 * C) (4 / a))
  have hB : 1 ≤ B := le_max_left _ _
  have hBC : 8 * C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBa : 4 ≤ B * a :=
    (div_le_iff₀ ha).mp ((le_max_right (8 * C) (4 / a)).trans (le_max_right _ _))
  let V := B ^ (1 / c)
  have hV : 1 ≤ V := Real.one_le_rpow hB (by positivity)
  have hVc : V ^ c = B := by rw [← Real.rpow_mul (by positivity : 0 ≤ B), one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one]
  refine ⟨V, hV, fun d => ⟨?_, ?_⟩⟩
  · rw [← threshold_zero V κ] at hV
    exact hV.trans (threshold_mono (by positivity) hκ.le (Nat.zero_le d))
  · have he : threshold V κ d ^ c = B * Real.exp (a * d) := by
      unfold threshold
      rw [Real.mul_rpow (by positivity : 0 ≤ V) (by positivity), hVc,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8)]
      congr 2
      dsimp [a]
      ring
    have hl := Real.add_one_le_exp (a * d)
    have hbound : B + 4 * (d : ℝ) ≤ threshold V κ d ^ c := by
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B),
        mul_le_mul_of_nonneg_right hBa (Nat.cast_nonneg d)]
    have hbexp : C * Real.exp (-B) ≤ 1 / 8 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos B)).2
      linarith only [Real.add_one_le_exp B, hBC]
    calc
      _ ≤ C * Real.exp (-B + (-4*d)) := by gcongr; linarith only [hbound]
      _ = (C * Real.exp (-B)) * Real.exp (-4*d) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbexp (Real.exp_nonneg _)

public theorem tsum_dist_le (i : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' j, f (Nat.dist i j)) ≤ 2 * ∑' d, f d := by
  let g (j : ℕ) : Bool × ℕ := (decide (i ≤ j), Nat.dist i j)
  have hg : Function.Injective g := by
    intro j k hjk
    have hb := congrArg Prod.fst hjk
    have hd := congrArg Prod.snd hjk
    change decide (i ≤ j) = decide (i ≤ k) at hb
    change Nat.dist i j = Nat.dist i k at hd
    by_cases hj : i ≤ j
    · have hk : i ≤ k := of_decide_eq_true (hb.symm.trans (decide_eq_true hj))
      rw [Nat.dist_eq_sub_of_le hj, Nat.dist_eq_sub_of_le hk] at hd
      omega
    · have hk : ¬ i ≤ k := of_decide_eq_false (hb ▸ decide_eq_false hj)
      rw [Nat.dist_eq_sub_of_le_right (by omega : j ≤ i),
        Nat.dist_eq_sub_of_le_right (by omega : k ≤ i)] at hd
      omega
  calc
    _ ≤ ∑' x : Bool × ℕ, f x.2 :=
      ENNReal.tsum_comp_le_tsum_of_injective hg (fun x => f x.2)
    _ = _ := by
      rw [ENNReal.tsum_prod']
      simp only [tsum_fintype, Fintype.sum_bool, two_mul]

private theorem exp_neg_le_half : Real.exp (-1) ≤ 2⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le

public theorem tail_le_geometric (d : ℕ) :
    ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-4*d)) ≤ (1/8 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞)^d := by
  have h : Real.exp (-4*d) ≤ (2⁻¹ : ℝ)^d := by
    calc
      _ ≤ Real.exp ((d : ℝ) * (-1)) := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
      _ = Real.exp (-1)^d := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_le_half _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by norm_num))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/8), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

public theorem weighted_tail_le_geometric (d : ℕ) :
    ENNReal.ofReal (Real.exp (2*d+1)) * ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-4*d)) ≤
      (2⁻¹ : ℝ≥0∞)^d := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [show Real.exp (2*d+1) * ((1/8 : ℝ) * Real.exp (-4*d)) =
      (Real.exp 1 / 8) * Real.exp (-2*d) by
        rw [mul_left_comm, ← Real.exp_add, show 2*(d:ℝ)+1+-4*d = 1+(-2*d) by ring, Real.exp_add]
        ring]
  have h : Real.exp (-2*d) ≤ (2⁻¹ : ℝ)^d := by
    calc
      _ ≤ Real.exp ((d : ℝ) * (-1)) := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
      _ = Real.exp (-1)^d := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_le_half _
  have hh : Real.exp 1 / 8 * Real.exp (-2*d) ≤ (2⁻¹ : ℝ)^d := by
    refine (mul_le_of_le_one_left (Real.exp_nonneg _) ?_).trans h
    linarith [Real.exp_one_lt_three]
  refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

public theorem tsum_geometric_after (k : ℕ) :
    (∑' d : ℕ, if k < d then (2⁻¹ : ℝ≥0∞)^d else 0) ≤ (2⁻¹ : ℝ≥0∞)^k := by
  classical
  have hfun : (fun d : ℕ => if k < d then (2⁻¹ : ℝ≥0∞)^d else 0) =
      fun d => if d ∈ Set.range (fun n : ℕ => n + (k+1)) then (2⁻¹ : ℝ≥0∞)^d else 0 := by
    funext d
    congr 1
    simp only [mem_range]
    exact propext ⟨fun h => ⟨d - (k+1), by omega⟩, fun ⟨n, hn⟩ => by omega⟩
  rw [hfun]
  change (∑' d : ℕ, (Set.range (fun n : ℕ => n + (k+1))).indicator
    (fun d => (2⁻¹ : ℝ≥0∞)^d) d) ≤ _
  rw [← tsum_subtype]
  let e : ℕ ≃ Set.range (fun n : ℕ => n + (k+1)) := Equiv.ofInjective _ (by
    intro a b h
    exact Nat.add_right_cancel h)
  rw [← e.tsum_eq]
  change (∑' n : ℕ, (2⁻¹ : ℝ≥0∞)^(n+(k+1))) ≤ _
  simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, pow_succ]
  rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

end KPZ.GoodScalesProof
