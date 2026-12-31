module

public import YMFlow.M2.Proofs.ScalingAll.FormPull

/-!
# `‖J^*F‖_(4)` and the absolute convergence for degree two

`(1 + |f - f'|) ≤ (1 + ρ(e,f))(1 + |e - e'|)(1 + ρ(e',f'))` and `(1 + ρ)⁴ ≤ C(c) e^{cρ/2}`, so
`‖J^*F‖_(4) ≤ B² ‖F‖_(4)` with the weighted row and column sums `B` of `J` (Pullback `wk_row_le`).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

theorem one_add_pow4_le {c : ℝ} (hc : 0 < c) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 + ρ) ^ 4 ≤ (1 + 8 / c) ^ 4 * Real.exp (c / 2 * ρ) := by
  have h1 : 1 + c / 8 * ρ ≤ Real.exp (c / 8 * ρ) := by
    linarith [Real.add_one_le_exp (c / 8 * ρ)]
  have he : 1 ≤ Real.exp (c / 8 * ρ) := Real.one_le_exp (by positivity)
  have h2 : 1 + ρ ≤ (1 + 8 / c) * Real.exp (c / 8 * ρ) := by
    have : ρ ≤ 8 / c * Real.exp (c / 8 * ρ) := by
      have h3 : c / 8 * ρ ≤ Real.exp (c / 8 * ρ) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 / c)
      rwa [show 8 / c * (c / 8 * ρ) = ρ by field_simp] at h5
    nlinarith
  have h3 : Real.exp (c / 2 * ρ) = Real.exp (c / 8 * ρ) ^ 4 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h3, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h2 4

theorem one_add_ldist_le (L : ℕ) (hL : 1 ≤ L) (e e' f f' : Link ℤ) :
    (1 + (ldist f f' : ℝ)) ≤ (1 + rho L e f) * (1 + (ldist e e' : ℝ)) * (1 + rho L e' f') := by
  have h := pdist_coarse_le L hL f.1 f'.1 e.1 e'.1
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
  have h1 : (pdist e.1 e'.1 : ℝ) / L ≤ ldist e e' := by
    unfold ldist; exact div_le_self (Nat.cast_nonneg _) hL0
  have hr := rho_nonneg L e f
  have hr' := rho_nonneg L e' f'
  have hr1 : rho L e f = (pdist e.1 (coarseZ L f.1) : ℝ) / L := rfl
  have hr2 : rho L e' f' = (pdist e'.1 (coarseZ L f'.1) : ℝ) / L := rfl
  have hl : (ldist f f' : ℝ) = pdist f.1 f'.1 := rfl
  have : (ldist f f' : ℝ) ≤ rho L e f + ldist e e' + rho L e' f' := by
    rw [hr1, hr2, hl]; linarith
  nlinarith [mul_nonneg hr hd, mul_nonneg hd hr', mul_nonneg hr hr', mul_nonneg (mul_nonneg hr hd) hr']

theorem w4_le (L : ℕ) (hL : 1 ≤ L) (e e' f f' : Link ℤ) :
    ENNReal.ofReal ((1 + (ldist f f' : ℝ)) ^ 4) ≤
      ENNReal.ofReal ((1 + rho L e f) ^ 4) * ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
        ENNReal.ofReal ((1 + rho L e' f') ^ 4) := by
  have hr := rho_nonneg L e f
  have hr' := rho_nonneg L e' f'
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (one_add_ldist_le L hL e e' f f') 4)

/-- `(1 + ρ)⁴|J| ≤ C(c) |J| e^{cρ/2}`. -/
theorem pw_le (L : ℕ) {c : ℝ} (hc : 0 < c) (J : Kern) (e f : Link ℤ) :
    ENNReal.ofReal ((1 + rho L e f) ^ 4) * ENNReal.ofReal |J e f| ≤
      ENNReal.ofReal ((1 + 8 / c) ^ 4) * wk L (c / 2) J e f := by
  unfold wk
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := one_add_pow4_le hc (rho_nonneg L e f)
  calc (1 + rho L e f) ^ 4 * |J e f| ≤ (1 + 8 / c) ^ 4 * Real.exp (c / 2 * rho L e f) * |J e f| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := by ring

theorem tsum_fin2_ennreal (g : (Fin 2 → Link ℤ) → ℝ≥0∞) :
    ∑' es, g es = ∑' e, ∑' e', g ![e, e'] := by
  rw [tsum_fin2]
  exact ENNReal.tsum_prod (f := fun a b => g ![a, b])

/-- **`‖J^*F‖_(4) ≤ B² ‖F‖_(4)`**. -/
theorem formNorm4_pull_le (L : ℕ) (hL : 1 ≤ L) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (J : Kern)
    (hK : ∀ e f, |J e f| ≤ C * Real.exp (-(c * rho L e f))) (F : Form N 2) :
    QuadForm.formNorm4 (formPullK J F) ≤
      (ENNReal.ofReal ((1 + 8 / c) ^ 4) * (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (c / 2)) *
        (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2)))))) ^ 2 * QuadForm.formNorm4 F := by
  set B := ENNReal.ofReal ((1 + 8 / c) ^ 4) * (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (c / 2)) *
        (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2))))) with hBdef
  have hν : c / 2 ≤ c / 2 := le_rfl
  set P : Link ℤ → Link ℤ → ℝ≥0∞ := fun e f =>
    ENNReal.ofReal ((1 + rho L e f) ^ 4) * ENNReal.ofReal |J e f| with hP
  have hrow : ∀ e, ∑' f, P e f ≤ B := fun e => by
    refine (ENNReal.tsum_le_tsum fun f => pw_le L hc J e f).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (wk_row_le L hL hν hc.le hC J hK e) _
  have hcol : ∀ f, ∑' e, P e f ≤ B := fun f => by
    refine (ENNReal.tsum_le_tsum fun e => pw_le L hc J e f).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (wk_col_le L hL hν hc.le hC J hK f) _
  set W : Link ℤ → Link ℤ → ℝ≥0∞ := fun e e' =>
    ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F ![e, e']‖₊ : ℝ≥0∞) with hW
  have hWle : ∀ e, ∑' e', W e e' ≤ QuadForm.formNorm4 F := fun e => by
    unfold QuadForm.formNorm4
    exact le_iSup (fun e => ∑' e', ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
      (‖F ![e, e']‖₊ : ℝ≥0∞)) e
  unfold QuadForm.formNorm4
  refine iSup_le fun f => ?_
  have hpt : ∀ f', ENNReal.ofReal ((1 + (ldist f f' : ℝ)) ^ 4) * (‖formPullK J F ![f, f']‖₊ : ℝ≥0∞) ≤
      ∑' e, ∑' e', P e f * W e e' * P e' f' := fun f' => by
    refine (mul_le_mul_right (nnnorm_pull_le J F ![f, f']) _).trans ?_
    rw [tsum_fin2_ennreal, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e' => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hP, hW]
    calc ENNReal.ofReal ((1 + (ldist f f' : ℝ)) ^ 4) *
          (ENNReal.ofReal |J e f| * ENNReal.ofReal |J e' f'| * (‖F ![e, e']‖₊ : ℝ≥0∞))
        ≤ ENNReal.ofReal ((1 + rho L e f) ^ 4) * ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) *
            ENNReal.ofReal ((1 + rho L e' f') ^ 4) *
          (ENNReal.ofReal |J e f| * ENNReal.ofReal |J e' f'| * (‖F ![e, e']‖₊ : ℝ≥0∞)) :=
          mul_le_mul_left (w4_le L hL e e' f f') _
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_comm]
  calc ∑' e, ∑' f', ∑' e', P e f * W e e' * P e' f'
      = ∑' e, P e f * ∑' e', W e e' * ∑' f', P e' f' := by
        refine tsum_congr fun e => ?_
        rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun e' => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun f' => by ring
    _ ≤ ∑' e, P e f * (QuadForm.formNorm4 F * B) := by
        refine ENNReal.tsum_le_tsum fun e => mul_le_mul_right ?_ _
        calc ∑' e', W e e' * ∑' f', P e' f' ≤ ∑' e', W e e' * B :=
              ENNReal.tsum_le_tsum fun e' => mul_le_mul_right (hrow e') _
          _ = (∑' e', W e e') * B := ENNReal.tsum_mul_right
          _ ≤ QuadForm.formNorm4 F * B := mul_le_mul_left (hWle e) _
    _ = (∑' e, P e f) * (QuadForm.formNorm4 F * B) := ENNReal.tsum_mul_right
    _ ≤ B * (QuadForm.formNorm4 F * B) := mul_le_mul_left (hcol f) _
    _ = B ^ 2 * QuadForm.formNorm4 F := by ring

end YMFlow.M2.Proofs.ScalingAll
