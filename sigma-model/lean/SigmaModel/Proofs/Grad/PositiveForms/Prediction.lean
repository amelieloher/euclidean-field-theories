module

public import SigmaModel.Statements.Grad.Velocity
public import SigmaModel.Proofs.Stiff.RegularSize.PredictionDifference

/-!
# Prediction estimates for GradVelocityPositiveForms
P2:L3424–3434. Apply the fine prediction difference to centred arrays
with controlled exponential growth in the coarse distance.
-/

public section

namespace SigmaModel.GradVelocityPositiveForms

open Compact

variable {g : Grid} {d : ℕ}

theorem prediction_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a B S : ℝ} (hB : 0 ≤ B)
    (hsum : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(a / 2) * siteDist X Y) ≤ S)
    {φ K} (hP : g.PredictionBound φ K a B)
    (hrow : ∀ x, ∑ Y, g.P φ K x Y = 1)
    (x : g.X) {c : ℝ} (hc : 0 ≤ c)
    (f : g.Y → F) (e : F)
    (hf : ∀ Y, ‖f Y - e‖ ≤ Real.exp ((a / 2) * siteDist (g.index x) Y) * c) :
    ‖(∑ Y, g.P φ K x Y • f Y) - e‖ ≤ B * S * c := by
  have h : (∑ Y, g.P φ K x Y • f Y) - e =
      ∑ Y, g.P φ K x Y • (f Y - e) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y : g.Y, (B * c) * Real.exp (-(a / 2) * siteDist (g.index x) Y) := by
      refine Finset.sum_le_sum fun Y _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hp := (le_add_of_nonneg_right (by positivity :
        0 ≤ (g.L : ℝ) * |g.P φ K (x + step g.fine g.fine 0) Y - g.P φ K x Y|)).trans
          (hP x Y 0)
      refine (mul_le_mul hp (hf Y) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show -(a / 2) * siteDist (g.index x) Y =
        -a * siteDist (g.index x) Y + (a / 2) * siteDist (g.index x) Y by ring, Real.exp_add]
      ring
    _ ≤ B * S * c := by
      rw [← Finset.mul_sum, mul_right_comm B S c]
      exact mul_le_mul_of_nonneg_left (hsum _) (mul_nonneg hB hc)

theorem prediction_apply_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a B S : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hsum : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(a / 2) * siteDist X Y) ≤ S)
    (hg : g.Legal) {φ K} (hP : g.PredictionBound φ K a B)
    (hrow : ∀ x, ∑ Y, g.P φ K x Y = 1)
    {x y : g.X} (hxy : siteDist x y = 1) {c : ℝ} (hc : 0 ≤ c)
    (f : g.Y → F) (e : F)
    (hf : ∀ Y, ‖f Y - e‖ ≤ Real.exp ((a / 2) * siteDist (g.index x) Y) * c) :
    ‖(∑ Y, g.P φ K y Y • f Y) - ∑ Y, g.P φ K x Y • f Y‖ ≤
      (B * Real.exp (3 * a) * S) / g.L * c := by
  have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast (by have := hg.2.1; omega : 1 ≤ g.L)
  have hL' : (0 : ℝ) < g.L := by linarith
  have h : (∑ Y, g.P φ K y Y • f Y) - (∑ Y, g.P φ K x Y • f Y) =
      ∑ Y, (g.P φ K y Y - g.P φ K x Y) • (f Y - e) := by
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
    abel
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y : g.Y, (B / g.L * Real.exp (3 * a) * c) *
        Real.exp (-(a / 2) * siteDist (g.index x) Y) := by
      refine Finset.sum_le_sum fun Y _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hp := RegularSizeEstimate.prediction_difference hg ha.le hB hP x y Y
      rw [hxy, Nat.cast_one, mul_one, mul_one] at hp
      refine (mul_le_mul hp (hf Y) (norm_nonneg _) (by positivity)).trans ?_
      have hdiv : a / g.L ≤ a := (div_le_iff₀ hL').mpr (le_mul_of_one_le_right ha.le hL)
      calc
        _ = (B / g.L * c) *
            Real.exp (2 * a + a / g.L - a / 2 * siteDist (g.index x) Y) := by
          rw [show 2 * a + a / g.L - a / 2 * siteDist (g.index x) Y =
            (2 * a + a / g.L - a * siteDist (g.index x) Y) +
              a / 2 * siteDist (g.index x) Y by ring, Real.exp_add]
          ring
        _ ≤ (B / g.L * c) * Real.exp (3 * a - a / 2 * siteDist (g.index x) Y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    _ ≤ (B * Real.exp (3 * a) * S) / g.L * c := by
      rw [← Finset.mul_sum]
      convert mul_le_mul_of_nonneg_left (hsum (g.index x))
        (show 0 ≤ B / g.L * Real.exp (3 * a) * c by positivity) using 1
      ring

end SigmaModel.GradVelocityPositiveForms
