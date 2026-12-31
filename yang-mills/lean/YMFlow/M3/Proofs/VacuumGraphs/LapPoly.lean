module

public import YMFlow.M3.Proofs.VacuumGraphs.LapHyp

/-!
# The polynomials of Laplace's estimate at order two

`polyP Y 2 0 = 1`, `polyP Y 2 1 = -Y₁`, `polyP Y 2 2 = Y₁²/2 - Y₂` (`polyP_two_*`), and the odd term vanishes:
`∫ e^{-Y₀} Y₁ = 0` for the coefficients `Ylap` (`integral_odd`: `Y₀` is even, `Y₁` odd). Hence the sum of
`laplace_estimate` at `n = 2` is `∫ e^{-Y₀} + s² ∫ e^{-Y₀}(Y₁²/2 - Y₂)` (`lap_sum_eq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory Finset YMFlow.Lib.Laplace YMFlow.Lib.Torus

theorem compSum_single {β : Type} [Fintype β] [DecidableEq β] {K k : ℕ} (g : (β → ℕ) → ℝ) (js₀ : β → ℕ)
    (hK : ∀ b, js₀ b ≤ K) (h1 : ∀ b, 1 ≤ js₀ b) (hs : ∑ b, js₀ b = k)
    (hu : ∀ js : β → ℕ, (∀ b, 1 ≤ js b) → ∑ b, js b = k → js = js₀) : compSum β K k g = g js₀ := by
  unfold compSum
  rw [Finset.sum_eq_single js₀ (fun js _ hne => if_neg fun h => hne (hu js h.1 h.2))
    (fun hn => absurd (mem_PF.2 hK) hn), if_pos ⟨h1, hs⟩]

theorem compSum_none {β : Type} [Fintype β] [DecidableEq β] {K k : ℕ} (g : (β → ℕ) → ℝ)
    (hn : ∀ js : β → ℕ, (∀ b, 1 ≤ js b) → ∑ b, js b ≠ k) : compSum β K k g = 0 :=
  sum_eq_zero fun js _ => if_neg fun h => hn js h.1 h.2

variable {E : Type} (Y : ℕ → E → ℝ) (y : E)

theorem polyP_two_zero : polyP Y 2 0 y = 1 := by
  unfold polyP
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    compSum_zero_of_nonempty (β := Fin 1), compSum_zero_of_nonempty (β := Fin 2),
    compSum_single (β := Fin 0) _ (fun b => b.elim0) (fun b => b.elim0) (fun b => b.elim0)
      (by simp) (fun js _ _ => funext fun b => b.elim0)]
  simp

theorem polyP_two_one : polyP Y 2 1 y = -Y 1 y := by
  unfold polyP
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, compSum_zero_of_isEmpty le_rfl,
    compSum_single _ (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl) (by simp)
      (fun js _ h => funext fun b => by rw [Fin.fin_one_eq_zero b]; simpa using h),
    compSum_none]
  · simp
  · intro js h1 hs
    rw [Fin.sum_univ_two] at hs
    have := h1 0; have := h1 1; omega

theorem polyP_two_two : polyP Y 2 2 y = Y 1 y ^ 2 / 2 - Y 2 y := by
  unfold polyP
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    compSum_zero_of_isEmpty (by norm_num),
    compSum_single _ (fun _ => 2) (fun _ => le_rfl) (fun _ => by norm_num) (by simp)
      (fun js _ h => funext fun b => by rw [Fin.fin_one_eq_zero b]; simpa using h),
    compSum_single _ (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl) (by simp)
      (fun js h1 h => funext fun b => by
        rw [Fin.sum_univ_two] at h
        have := h1 0; have := h1 1
        fin_cases b <;> simp <;> omega)]
  simp
  ring

section Odd

variable {ι : Type} [Fintype ι] (f u w : EuclideanSpace ℝ ι → ℝ)

theorem Ylap_neg_zero (y : EuclideanSpace ℝ ι) : Ylap f u w 0 (-y) = Ylap f u w 0 y := by
  rw [← neg_one_smul ℝ y, Ylap_zero, Ylap_zero, tcoef_smul]
  norm_num

theorem Ylap_neg_one (y : EuclideanSpace ℝ ι) : Ylap f u w 1 (-y) = -Ylap f u w 1 y := by
  rw [← neg_one_smul ℝ y, Ylap_one, Ylap_one, tcoef_smul, tcoef_smul]
  ring

theorem integral_comp_neg_eq (g : EuclideanSpace ℝ ι → ℝ) : ∫ y, g (-y) = ∫ y, g y := by
  have := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ ι)) g (-1)
  simpa using this

theorem integral_odd : ∫ y, Real.exp (-Ylap f u w 0 y) * Ylap f u w 1 y = 0 := by
  have h := integral_comp_neg_eq (fun y => Real.exp (-Ylap f u w 0 y) * Ylap f u w 1 y)
  simp only [Ylap_neg_zero, Ylap_neg_one, mul_neg, integral_neg] at h
  linarith

/-- The sum of `laplace_estimate` at `n = 2`. -/
theorem lap_sum_eq (s : ℝ) :
    ∑ m ∈ range (2 + 1), s ^ m * ∫ y, Real.exp (-Ylap f u w 0 y) * polyP (Ylap f u w) 2 m y =
      (∫ y, Real.exp (-Ylap f u w 0 y)) +
        s ^ 2 * ∫ y, Real.exp (-Ylap f u w 0 y) * (Ylap f u w 1 y ^ 2 / 2 - Ylap f u w 2 y) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, polyP_two_zero, polyP_two_one, polyP_two_two,
    mul_one, mul_neg, integral_neg, integral_odd, neg_zero, mul_zero, zero_add, pow_zero, one_mul, add_zero]

end Odd

end YMFlow.M3.Proofs.VacuumGraphs
