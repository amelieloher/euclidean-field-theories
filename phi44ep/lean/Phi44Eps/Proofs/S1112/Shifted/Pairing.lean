module

public import Phi44Eps.Proofs.S1112.Shifted.Weights

/-!
# Two powers with different centres

Paper `paper/phi44eps.tex`, lines 4372–4377. For `3/2 ≤ α ≤ 8/5`: `∫|x-y|⁻²|x|^{α-3} dx ≤ C|y|^{α-2}` for `y ≠ 0`, and `∫_{|x-y| < 1} |x-y|^{α-2}|x|^{α-3} dx ≤ C`. The first integral is divided according to the points at
a distance less than `|y|/2` from `0`, less than `|y|/2` from `y`, and the others.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Shifted

private theorem lintegral_shift {s : ℝ} (y : Space) {S : Set Space} (hS : MeasurableSet S) :
    ∫⁻ x, {x | x - y ∈ S}.indicator (fun x => power s (x - y)) x = ∫⁻ x in S, power s x := by
  rw [← lintegral_indicator hS]
  exact lintegral_sub_right_eq_self (S.indicator (power s)) y

private theorem measurableSet_near (ρ : ℝ) : MeasurableSet {x : Space | ‖x‖ < ρ} := measurableSet_lt measurable_norm measurable_const

private theorem measurableSet_far (ρ : ℝ) : MeasurableSet {x : Space | ρ ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm

/-- The constant of the first bound. -/
@[expose] noncomputable def pairConst : ℝ≥0∞ := 2 * (innerConst + innerConst + (outerConst + outerConst)) + 1

theorem pairConst_lt_top : pairConst < ⊤ := by
  have h1 := innerConst_lt_top
  have h2 := outerConst_lt_top
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h1, h1⟩, ENNReal.add_lt_top.2 ⟨h2, h2⟩⟩), by simp⟩

/-- `∫|x-y|⁻²|x|^{α-3} dx ≤ C|y|^{α-2}`; for `y = 0` the right side is `∞`. -/
theorem lintegral_two_powers_le {α : ℝ} (h1 : 3 / 2 ≤ α) (h2 : α ≤ 8 / 5) (y : Space) :
    ∫⁻ x, power 2 (x - y) * power (3 - α) x ≤ pairConst * power (2 - α) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · have e : power (2 - α) (0 : Space) = ⊤ := by rw [power, enorm_zero, ENNReal.zero_rpow_of_neg (by linarith)]
    rw [e, ENNReal.mul_top (by simp [pairConst])]
    exact le_top
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖y‖ / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  -- a power at a distance at least `ρ`
  have hfar (s : ℝ) (hs : 0 ≤ s) (z : Space) (hz : ρ ≤ ‖z‖) : power s z ≤ ENNReal.ofReal (ρ ^ (-s)) := by
    rw [← ENNReal.ofReal_rpow_of_pos hρ0, power, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hz) hs)
  have hpt (x : Space) : power 2 (x - y) * power (3 - α) x ≤
      ENNReal.ofReal (ρ ^ (-2 : ℝ)) * {x : Space | ‖x‖ < ρ}.indicator (power (3 - α)) x +
      ENNReal.ofReal (ρ ^ (-(3 - α))) * {x : Space | x - y ∈ {z : Space | ‖z‖ < ρ}}.indicator (fun x => power 2 (x - y)) x +
      ({x : Space | x - y ∈ {z : Space | ρ ≤ ‖z‖}}.indicator (fun x => power (5 - α) (x - y)) x + {x : Space | ρ ≤ ‖x‖}.indicator (power (5 - α)) x) := by
    have htri : 2 * ρ ≤ ‖x - y‖ + ‖x‖ := by
      have := norm_sub_le x (x - y)
      rw [sub_sub_cancel] at this
      linarith
    by_cases c1 : ‖x‖ < ρ
    · refine le_trans ?_ (le_self_add.trans le_self_add)
      rw [indicator_of_mem (show x ∈ {x : Space | ‖x‖ < ρ} from c1)]
      exact mul_le_mul_left (hfar 2 (by norm_num) _ (by linarith)) _
    · by_cases c2 : ‖x - y‖ < ρ
      · refine le_trans ?_ (le_add_self.trans le_self_add)
        rw [indicator_of_mem (show x ∈ {x : Space | x - y ∈ {z : Space | ‖z‖ < ρ}} from c2), mul_comm]
        exact mul_le_mul_left (hfar (3 - α) (by linarith) _ (not_lt.1 c1)) _
      · refine le_trans ?_ le_add_self
        rw [indicator_of_mem (show x ∈ {x : Space | x - y ∈ {z : Space | ρ ≤ ‖z‖}} from not_lt.1 c2), indicator_of_mem (show x ∈ {x : Space | ρ ≤ ‖x‖} from not_lt.1 c1)]
        refine (power_mul_le two_pos (by linarith) _ _).trans_eq ?_
        rw [show 2 + (3 - α) = 5 - α by ring]
  have m1 (s : ℝ) : Measurable ({x : Space | ‖x‖ < ρ}.indicator (power s)) := (measurable_power s).indicator (measurableSet_near ρ)
  have m2 (s : ℝ) : Measurable ({x : Space | x - y ∈ {z : Space | ‖z‖ < ρ}}.indicator fun x => power s (x - y)) :=
    ((measurable_power s).comp (measurable_id.sub_const y)).indicator ((measurable_id.sub_const y) (measurableSet_near ρ))
  have m3 (s : ℝ) : Measurable ({x : Space | x - y ∈ {z : Space | ρ ≤ ‖z‖}}.indicator fun x => power s (x - y)) :=
    ((measurable_power s).comp (measurable_id.sub_const y)).indicator ((measurable_id.sub_const y) (measurableSet_far ρ))
  have i1 := inner_le (s := 3 - α) (by linarith) hρ0
  have i2 := inner_le (s := 2) (by norm_num) hρ0
  have i3 := outer_le (s := 5 - α) (by linarith) hρ0
  have p1 : ENNReal.ofReal (ρ ^ (-2 : ℝ)) * ENNReal.ofReal (ρ ^ (3 - (3 - α))) = ENNReal.ofReal (ρ ^ (α - 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _), ← Real.rpow_add hρ0]
    ring_nf
  have p2 : ENNReal.ofReal (ρ ^ (-(3 - α))) * ENNReal.ofReal (ρ ^ (3 - 2 : ℝ)) = ENNReal.ofReal (ρ ^ (α - 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _), ← Real.rpow_add hρ0]
    ring_nf
  have p3 : ENNReal.ofReal (ρ ^ (3 - (5 - α))) = ENNReal.ofReal (ρ ^ (α - 2)) := by ring_nf
  have p4 : ENNReal.ofReal (ρ ^ (α - 2)) ≤ 2 * power (2 - α) y := by
    have q1 : ρ ^ (α - 2) = 2 ^ (2 - α) * ‖y‖ ^ (α - 2) := by
      rw [hρ, Real.div_rpow (norm_nonneg y) two_pos.le, div_eq_inv_mul, ← Real.rpow_neg two_pos.le, neg_sub]
    have q2 : (2 : ℝ) ^ (2 - α) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) (by linarith : 2 - α ≤ 1)
    rw [q1, ENNReal.ofReal_mul (by positivity), power, neg_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy)]
    refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal q2).trans_eq (by simp)) _
  calc ∫⁻ x, power 2 (x - y) * power (3 - α) x ≤ _ := lintegral_mono hpt
    _ = ENNReal.ofReal (ρ ^ (-2 : ℝ)) * (∫⁻ x in {x : Space | ‖x‖ < ρ}, power (3 - α) x) + ENNReal.ofReal (ρ ^ (-(3 - α))) * (∫⁻ x in {x : Space | ‖x‖ < ρ}, power 2 x) +
        ((∫⁻ x in {x : Space | ρ ≤ ‖x‖}, power (5 - α) x) + ∫⁻ x in {x : Space | ρ ≤ ‖x‖}, power (5 - α) x) := by
      have m4 : Measurable fun x => ENNReal.ofReal (ρ ^ (-2 : ℝ)) * {x : Space | ‖x‖ < ρ}.indicator (power (3 - α)) x +
          ENNReal.ofReal (ρ ^ (-(3 - α))) * {x : Space | x - y ∈ {z : Space | ‖z‖ < ρ}}.indicator (fun x => power 2 (x - y)) x :=
        ((m1 _).const_mul _).add ((m2 _).const_mul _)
      rw [lintegral_add_left m4, lintegral_add_left ((m1 _).const_mul _), lintegral_add_left (m3 _), lintegral_const_mul _ (m1 _),
        lintegral_const_mul _ (m2 _), lintegral_shift y (measurableSet_near ρ), lintegral_shift y (measurableSet_far ρ), lintegral_indicator (measurableSet_near ρ),
        lintegral_indicator (measurableSet_far ρ)]
    _ ≤ ENNReal.ofReal (ρ ^ (α - 2)) * innerConst + ENNReal.ofReal (ρ ^ (α - 2)) * innerConst + (ENNReal.ofReal (ρ ^ (α - 2)) * outerConst + ENNReal.ofReal (ρ ^ (α - 2)) * outerConst) := by
      rw [p3] at i3
      refine add_le_add (add_le_add ?_ ?_) (add_le_add i3 i3)
      · rw [← p1, mul_assoc]
        exact mul_le_mul_right i1 _
      · nth_rw 1 [← p2]
        rw [mul_assoc]
        exact mul_le_mul_right i2 _
    _ = ENNReal.ofReal (ρ ^ (α - 2)) * (innerConst + innerConst + (outerConst + outerConst)) := by ring
    _ ≤ 2 * power (2 - α) y * (innerConst + innerConst + (outerConst + outerConst)) := mul_le_mul_left p4 _
    _ = 2 * (innerConst + innerConst + (outerConst + outerConst)) * power (2 - α) y := by ring
    _ ≤ pairConst * power (2 - α) y := mul_le_mul_left le_self_add _

/-- `∫_{|x-y| < 1} |x-y|^{α-2}|x|^{α-3} dx ≤ C`. -/
theorem lintegral_near_powers_le {α : ℝ} (h1 : 3 / 2 ≤ α) (h2 : α ≤ 8 / 5) (y : Space) :
    ∫⁻ x in {x : Space | ‖x - y‖ < 1}, power (2 - α) (x - y) * power (3 - α) x ≤ innerConst + innerConst := by
  have hS : MeasurableSet {x : Space | ‖x - y‖ < 1} := measurableSet_lt (by fun_prop) measurable_const
  have i := inner_le (s := 5 / 2) le_rfl one_pos
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at i
  have hexp (s : ℝ) (hs : s ≤ 5 / 2) (z : Space) (hz : ‖z‖ < 1) : power s z ≤ power (5 / 2) z := by
    have h3 : ‖z‖ₑ ≤ 1 := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hz.le
    exact ENNReal.rpow_le_rpow_of_exponent_ge h3 (by linarith)
  have hpt (x : Space) : {x : Space | ‖x - y‖ < 1}.indicator (fun x => power (2 - α) (x - y) * power (3 - α) x) x ≤
      {x : Space | x - y ∈ {z : Space | ‖z‖ < 1}}.indicator (fun x => power (5 / 2) (x - y)) x + {x : Space | ‖x‖ < 1}.indicator (power (5 / 2)) x := by
    by_cases c1 : ‖x - y‖ < 1
    · rw [indicator_of_mem (show x ∈ {x : Space | ‖x - y‖ < 1} from c1), indicator_of_mem (show x ∈ {x : Space | x - y ∈ {z : Space | ‖z‖ < 1}} from c1)]
      by_cases c2 : ‖x‖ < 1
      · rw [indicator_of_mem (show x ∈ {x : Space | ‖x‖ < 1} from c2)]
        exact (power_mul_le (by linarith) (by linarith) _ _).trans (add_le_add (hexp _ (by linarith) _ c1) (hexp _ (by linarith) _ c2))
      · refine le_trans ?_ le_self_add
        have h3 : power (3 - α) x ≤ 1 := by
          rw [power, ENNReal.rpow_neg, ENNReal.inv_le_one]
          exact ENNReal.one_le_rpow (by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (not_lt.1 c2)) (by linarith)
        exact (mul_le_mul' (hexp _ (by linarith) _ c1) h3).trans_eq (mul_one _)
    · rw [indicator_of_notMem (show x ∉ {x : Space | ‖x - y‖ < 1} from c1)]
      exact zero_le
  rw [← lintegral_indicator hS]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ ((measurable_power _).indicator (measurableSet_near 1)), lintegral_shift y (measurableSet_near 1), lintegral_indicator (measurableSet_near 1)]
  exact add_le_add i i

end Phi44Eps.Proofs.Shifted
