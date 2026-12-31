module

public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Proofs.Mob.ProjectionStep.Scalar
public import SigmaModel.Proofs.Mob.ProjectionStep.Moment

/-! Proof of MobProjectionStep, p.mob.direction/ii, L5313–L5322.
The angular power expansion precedes the normalization, so its quadratic remainder
only uses the fourth moment of the child chords. -/

public section

namespace SigmaModel

open MobProjectionStepTools Matrix Finset
open scoped Matrix.Norms.L2Operator

private theorem scaled_power {α m x order : ℝ} (ha : 0 ≤ α) (hm : 0 ≤ m)
    (hx : 0 ≤ x) :
    (Real.sqrt α / m * x) ^ order =
      (α ^ (order / 2) / m ^ order) * (x ^ 2) ^ (order / 2) := by
  rw [Real.mul_rpow (div_nonneg (Real.sqrt_nonneg _) hm) hx,
    Real.div_rpow (Real.sqrt_nonneg _) hm, Real.sqrt_eq_rpow, ← Real.rpow_mul ha,
    ← Real.rpow_natCast_mul hx]
  rw [show (1 / 2 : ℝ) * order = order / 2 by ring,
    show ((2 : ℕ) : ℝ) * (order / 2) = order by push_cast; ring]

theorem MobProjectionStep.proof : MobProjectionStep.Stmt := by
  intro n hn order ho
  obtain ⟨K, hK, hpow⟩ := mean_projection_power (order / 2) (by linarith)
  obtain ⟨J, hJ, hscalar⟩ := scalar_numerator n hn order ho
  let C := max K J
  let d := (1 / 2 : ℝ) ^ order
  have hC : 0 ≤ C := hK.trans (le_max_left _ _)
  have hd : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C / d, div_nonneg hC hd.le, ?_⟩
  intro ι _ _ e v α m ha ha' hm hm' w hw he P M Δ Q
  have ha0 : 0 ≤ α := by linarith
  have hm0 : 0 < m := by linarith
  have ho0 : 0 ≤ order := by linarith
  let s := (1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n
  let r := order / 2
  let a := α ^ r
  let b := m ^ order
  let c := (Fintype.card ι : ℝ)⁻¹
  let A := c * ∑ i, (‖Q i‖ ^ 2) ^ r
  let V := c * ∑ i, ‖(v i : Amb n) - (e : Amb n)‖ ^ 4
  let R := (1 - α) ^ 2 + |m - α ^ spinNu n 1|
  have ha0' : 0 ≤ a := Real.rpow_nonneg ha0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one ha0 ha' (by dsimp [r]; linarith)
  have hb : 0 < b := Real.rpow_pos_of_pos hm0 _
  have hdb : d ≤ b := Real.rpow_le_rpow (by norm_num) hm ho0
  have hV : 0 ≤ V := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
  have hR : 0 ≤ R := add_nonneg (sq_nonneg _) (abs_nonneg _)
  have hΔ : 0 ≤ Δ := norm_nonneg _
  have h₁ : |A - (1 - r * s)| ≤ K * (Δ + V) :=
    hpow n ι e v w hw he s
  have h₂ : |a * (1 - r * s) - b| ≤ J * R :=
    hscalar α m ⟨ha0, ha'⟩ ⟨hm0.le, hm'⟩
  have hN : |a * A - b| ≤ C * (Δ + V + R) := by
    calc
      _ = |a * (A - (1 - r * s)) + (a * (1 - r * s) - b)| := by
        congr 1
        ring
      _ ≤ a * |A - (1 - r * s)| + |a * (1 - r * s) - b| := by
        simpa only [abs_mul, abs_of_nonneg ha0'] using
          abs_add_le (a * (A - (1 - r * s))) (a * (1 - r * s) - b)
      _ ≤ K * (Δ + V) + J * R := by
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha1).trans h₁) h₂
      _ ≤ _ := by
        rw [mul_add C (Δ + V) R]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hΔ hV))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  have hEq : c * (∑ i, (Real.sqrt α / m * ‖Q i‖) ^ order) = a * A / b := by
    simp only [scaled_power ha0 hm0.le (norm_nonneg _)]
    change c * (∑ i, (a / b) * (‖Q i‖ ^ 2) ^ r) = a * A / b
    rw [← mul_sum]
    dsimp only [A]
    ring
  change |c * (∑ i, (Real.sqrt α / m * ‖Q i‖) ^ order) - 1| ≤
    C / d * (Δ + |m - α ^ spinNu n 1| + (1 - α) ^ 2 + V)
  rw [hEq, div_sub_one hb.ne', abs_div, abs_of_nonneg hb.le]
  calc
    _ ≤ (C * (Δ + V + R)) / b := div_le_div_of_nonneg_right hN hb.le
    _ ≤ (C * (Δ + V + R)) / d :=
      div_le_div_of_nonneg_left (mul_nonneg hC (add_nonneg (add_nonneg hΔ hV) hR)) hd hdb
    _ = _ := by dsimp [R]; ring

end SigmaModel
