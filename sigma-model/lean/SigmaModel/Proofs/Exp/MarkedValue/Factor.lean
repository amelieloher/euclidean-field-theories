module

public import SigmaModel.Proofs.Exp.MarkedValue.Tests

/-!
# Compulsory factor absorption for MarkedValue (L1572–L1575)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset MeasureTheory
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
variable {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

noncomputable def volumeConst (n : ℕ) : ℝ :=
  1 + (n : ℝ) * (4 + |Real.log (2 * Real.pi)|) + |Real.log (chartJ0 n)|

theorem volumeConst_pos (n : ℕ) : 0 < volumeConst n := by
  unfold volumeConst
  positivity

theorem gaussVol_pos (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    0 < gaussVol n b := by
  have hm : 0 < (volume : Measure (Amb n)).toSphere.real Set.univ :=
    ENNReal.toReal_pos (sphere_measure_ne_zero hn) (measure_ne_top _ _)
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hb) _)
    (inv_pos.mpr hm)

theorem log_gaussVol_bound (hn : 1 ≤ n) {b M : ℝ} (hb : 1 ≤ b) (hM : 0 ≤ M)
    (hlog : Real.log b ≤ M + 2) :
    -Real.log (gaussVol n b) ≤ volumeConst n * (1 + M) := by
  have hb' := zero_lt_one.trans_le hb
  have hm : 0 < (volume : Measure (Amb n)).toSphere.real Set.univ :=
    ENNReal.toReal_pos (sphere_measure_ne_zero (by omega : 0 < n)) (measure_ne_top _ _)
  have hj : 0 < chartJ0 n := inv_pos.mpr hm
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have h₃ : ((n : ℝ) - 1) / 2 ≤ n := by linarith
  have h₄ : 0 ≤ M + 2 + |Real.log (2 * Real.pi)| := by positivity
  unfold gaussVol
  rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' hj.ne',
    Real.log_rpow (by positivity), Real.log_div (by positivity) hb'.ne']
  have h₅ : Real.log b - Real.log (2 * Real.pi) ≤ M + 2 + |Real.log (2 * Real.pi)| := by
    linarith [neg_abs_le (Real.log (2 * Real.pi))]
  have h₆ := mul_le_mul_of_nonneg_right h₅ h₂
  have h₇ := mul_le_mul_of_nonneg_left h₃ h₄
  unfold volumeConst
  nlinarith [neg_abs_le (Real.log (chartJ0 n)),
    mul_nonneg hM (abs_nonneg (Real.log (chartJ0 n))),
    mul_nonneg hM (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (abs_nonneg (Real.log (2 * Real.pi)))), mul_nonneg hM (Nat.cast_nonneg (α := ℝ) n)]

theorem factor_bound {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    (hKu : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1 / 4)
    (hb : 0 < X.b) (hn : 0 < n)
    {B V J : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hvol : -Real.log (gaussVol n X.b) ≤ B)
    (hconst : ∀ x, |X.nuFree n (X.T.lift x)| ≤ V)
    (hwin : ∀ x ∈ X.free s.B s.m, |X.nu s.B s.m x| ≤ V)
    (hf : ((X.fixed s.B s.m).card : ℝ) ≤ J)
    (h4 : (((X.free s.B s.m).filter fun x => X.Near s.m 4 (X.T.sitePlace x)).card : ℝ) ≤ J)
    (h14 : (((X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x)).card : ℝ) ≤ J) :
    |X.marked s act A| ≤ Real.exp (-X.b * X.assigned s A + (B + 3 * V + 1) * J) := by
  have hvol' : |(gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card| ≤ Real.exp (B * J) := by
    have hp := gaussVol_pos hn hb
    rw [abs_of_nonneg (by positivity : 0 ≤ (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card)]
    rw [← Real.exp_log (inv_pos.mpr hp), ← Real.exp_nat_mul, Real.log_inv]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ((X.fixed s.B s.m).card : ℝ) * B :=
        mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_comm B J]; exact mul_le_mul_of_nonneg_right hf hB
  have hv₁ : -(∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x)) ≤ V * J := by
    rw [← sum_neg_distrib]
    calc
      _ ≤ ∑ _x ∈ X.fixed s.B s.m, V := sum_le_sum fun x _ => by linarith [(abs_le.mp (hconst x)).1]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm V J]
        exact mul_le_mul_of_nonneg_right hf hV
  have hv₂ : (∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
      (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) ≤ 2 * V * J := by
    unfold StepOn.within
    rw [← sum_filter]
    calc
      _ ≤ ∑ _x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 4 (X.T.sitePlace x)), 2 * V :=
        sum_le_sum fun x hx => by
          linarith [(abs_le.mp (hwin x (mem_filter.mp hx).1)).2, (abs_le.mp (hconst x)).1]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm (2 * V) J]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have htest := tests_range (s := s) (act := act) hg hA
  have htest' : |X.markTests s act A| ≤ 1 := by simpa [abs_of_nonneg htest.1] using htest.2
  have hchart : |∏ x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 14 (X.T.sitePlace x)),
      X.cutA (X.turnSq s.V s.q x) * (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹| ≤
      Real.exp J := by
    rw [abs_prod]
    calc
      _ ≤ ∏ _x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 14 (X.T.sitePlace x)),
          Real.exp 1 := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ =>
        (chart_factor hKu hsmall x (s := s)).trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ ≤ _ := by
        rw [prod_const, ← Real.exp_nat_mul, mul_one]
        exact Real.exp_le_exp.mpr h14
  have hcut : |∏ x ∈ (X.free s.B s.m).filter (fun x => X.Near s.m 20 (X.T.sitePlace x)),
      X.cutB (X.turnSq s.V s.q x)| ≤ 1 := by
    rw [abs_prod]
    apply prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro x _
    unfold StepOn.cutB Bg.descendingCutoff
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg
      ((X.turnSq s.V s.q x - (2 * X.Kc * X.u) ^ 2) /
        ((3 * X.Kc * X.u) ^ 2 - (2 * X.Kc * X.u) ^ 2))]
  have hexp : Real.exp (-X.b * X.assigned s A -
      ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
      ∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
        (X.nu s.B s.m x - X.nuFree n (X.T.lift x))) ≤
      Real.exp (-X.b * X.assigned s A + 3 * V * J) := Real.exp_le_exp.mpr (by linarith)
  unfold StepOn.marked
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hvol' hexp (by positivity)
    (by positivity)) htest' (abs_nonneg _) (by positivity)) hchart (abs_nonneg _) (by positivity))
    hcut (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  ring_nf
  rfl

end SigmaModel.MarkedValue
