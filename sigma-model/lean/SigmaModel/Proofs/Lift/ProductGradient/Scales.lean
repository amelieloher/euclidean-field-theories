module

public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Scalar recurrence and stiffness estimates at L4287–L4289. -/

public section

namespace SigmaModel.LiftProductGradient

open SpinPredictionBounds

/-- A logarithmic budget with a constant term gives a power estimate for a
backwards square recurrence. -/
theorem backwardGronwall_power_bound (G w : ℕ → ℝ) (k i : ℕ) (hi : i ≤ k)
    {a H initial r : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hinit : 0 ≤ initial) (hr : 1 ≤ r) (hw : ∀ j, 0 ≤ w j)
    (hRec : ∀ j ≤ k, G j ^ 2 ≤ a * initial ^ 2 +
      ∑ l ∈ Finset.Ico j k, w l * G (l + 1) ^ 2)
    (hBudget : (∑ j ∈ Finset.Ico i k, w j) ≤ H * (1 + Real.log r)) :
    G i ≤ (1 + a * Real.exp H + H) * r ^ (1 + a * Real.exp H + H) * initial := by
  let C := 1 + a * Real.exp H + H
  have hC : 1 ≤ C := by dsimp [C]; linarith [mul_pos ha (Real.exp_pos H)]
  have hC0 : 0 ≤ C := by linarith
  have hr0 : 0 < r := by linarith
  have hpow : G i ^ 2 ≤ (a * initial ^ 2) *
      Real.exp (∑ j ∈ Finset.Ico i k, w j) :=
    liftBackwardGronwall (fun j => G j ^ 2) w (a * initial ^ 2) i k hi
      (fun _ => sq_nonneg _) hw hRec
  have hcoeff : a * Real.exp H ≤ C ^ 2 := by
    have hle : a * Real.exp H ≤ C := by dsimp [C]; linarith
    nlinarith
  have hexp : H ≤ 2 * C := by dsimp [C]; linarith [mul_pos ha (Real.exp_pos H)]
  have hb : 0 ≤ (C * r ^ C * initial) := by positivity
  have hbound : G i ^ 2 ≤ (C * r ^ C * initial) ^ 2 := calc
    _ ≤ a * initial ^ 2 * Real.exp (H * (1 + Real.log r)) :=
      hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBudget) (by positivity))
    _ = (a * Real.exp H) * r ^ H * initial ^ 2 := by
      rw [mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log r) H]
      ring
    _ ≤ C ^ 2 * r ^ (2 * C) * initial ^ 2 := by
      gcongr
    _ = _ := by
      rw [mul_comm 2 C, Real.rpow_mul hr0.le, Real.rpow_two]
      ring
  exact le_of_abs_le ((abs_le.mpr ⟨by nlinarith, by nlinarith⟩ : |G i| ≤ _))

/-- The reciprocal stiffness sum is bounded by one plus the logarithm of the
strength ratio, assuming only the remaining strengths and their uniform errors. -/
theorem remaining_reciprocal_log_budget {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧
      ∀ (β : ℝ) (b B : ℕ → ℝ) (k : ℕ), T ≤ B k →
      (∀ j ≤ k, IsRemaining n β ((L : ℝ) ^ j) (B j) ∧ |b j - B j| ≤ M) →
      ∀ i ≤ k, (∑ j ∈ Finset.Ico i k, (b j)⁻¹) ≤ C * (1 + Real.log (B i / B k)) := by
  let γ := stiffGamma n L
  have hγ : 0 < γ := gamma_pos hn hL
  let K := 2 * M + 2 * γ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨S, U, hS, hU, hsum⟩ := DriftReciprocalSums.proof n L hn hL K hK
  let T := U + M + 2
  refine ⟨(S + 1) / γ, T, by positivity, by dsimp [T]; linarith, ?_⟩
  intro β b B k hT hscale i hi
  have hBk : 1 ≤ B k := by dsimp [T] at hT; linarith
  have hmono (j : ℕ) (hj : j ≤ k) : B k ≤ B j :=
    remaining_anti hn hL (hscale j hj).1 (hscale k le_rfl).1 hj
  have hb (j : ℕ) (hj : j ≤ k) : 0 < b j := by
    have h := abs_le.mp (hscale j hj).2
    have := hmono j hj
    dsimp [T] at hT
    linarith
  have hr : 1 ≤ B i / B k := (one_le_div (by linarith)).2 (hmono i hi)
  have hl := Real.log_nonneg hr
  by_cases he : i = k
  · subst i
    simp only [Finset.Ico_self, Finset.sum_empty]
    positivity
  have hstep (j : ℕ) (hj : j ∈ Finset.Ico i k) : |b (j+1) - b j| ≤ K := by
    have hj' := (Finset.mem_Ico.mp hj).2
    have hgap := remaining_spacing hn hL (hscale j hj'.le).1
      (hscale (j+1) hj').1 (Nat.le_succ j) (hBk.trans (hmono _ hj'))
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, mul_one] at hgap
    have hmono' := remaining_anti hn hL (hscale j hj'.le).1
      (hscale (j+1) hj').1 (Nat.le_succ j)
    have h1 := abs_le.mp (hscale j hj'.le).2
    have h2 := abs_le.mp (hscale (j+1) hj').2
    apply abs_le.mpr
    dsimp [K]
    constructor <;> linarith
  have hsum' := (hsum β i k b B (lt_of_le_of_ne hi he)
    (by dsimp [T] at hT; linarith) (fun j hj => by
      have hj' := (Finset.mem_Icc.mp hj).2
      exact ⟨(hscale j hj').1, hb j hj', (hscale j hj').2.trans (by dsimp [K]; linarith)⟩)
    hstep).2
  change |γ * (∑ j ∈ Finset.Ico i k, (b j)⁻¹) - Real.log (B i / B k)| ≤
    S / B k at hsum'
  have hupper := (abs_le.mp hsum').2
  have hsmall := div_le_self hS.le hBk
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hγ).2
  nlinarith [mul_nonneg hS.le hl]

end SigmaModel.LiftProductGradient
