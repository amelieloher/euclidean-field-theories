module

public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart09

/-!
# BypartsP, helper (copied from M1 Byparts): the exponential chart of Haar measure on one link

`HaarChart.changeVariables` for functions which vanish outside the image of the ball, with the
`su(N)`-side integrand given on the ball and vanishing outside a smaller closed ball (Bochner and lower
integrals).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow

variable {N : ℕ}

/-- Change of variables for lower integrals of measurable nonnegative functions (no bound: truncation at
`n` and monotone convergence). -/
theorem lintegral_chart_nn (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) {Ψ : SU N → ℝ}
    (hΨm : Measurable Ψ) (hΨp : ∀ V, 0 ≤ Ψ V)
    (hΨ0 : ∀ V, V ∉ expSU '' ball (0 : Lie N) H.r → Ψ V = 0)
    {Θ : Lie N → ℝ} (hΘ : ∀ X ∈ ball (0 : Lie N) H.r, Θ X = Ψ (expSU X) * H.J X)
    (hΘ0 : ∀ X : Lie N, ρ < ‖X‖ → Θ X = 0) :
    ∫⁻ V, ENNReal.ofReal (Ψ V) ∂haarSU N = ∫⁻ X, ENNReal.ofReal (Θ X) := by
  have hsub : closedBall (0 : Lie N) ρ ⊆ ball 0 H.r := closedBall_subset_ball hρ
  have hJc : ContinuousOn H.J (closedBall (0 : Lie N) ρ) :=
    (H.J_smooth.continuousOn).mono hsub
  set Θn : ℕ → Lie N → ℝ := fun n => (closedBall (0 : Lie N) ρ).indicator
    fun X => min (Ψ (expSU X)) n * H.J X
  have hn : ∀ n : ℕ, ∫⁻ V, ENNReal.ofReal (min (Ψ V) n) ∂haarSU N =
      ∫⁻ X, ENNReal.ofReal (Θn n X) := by
    intro n
    refine Lib.SUChart.lintegral_chart H hρ (hΨm.min measurable_const) (M := n) (fun V => ?_)
      (fun V => le_min (hΨp V) (Nat.cast_nonneg n)) (fun V hV => by simp [hΨ0 V hV])
      (fun X hXb => ?_) (fun X hX => ?_)
    · rw [abs_of_nonneg (le_min (hΨp V) (Nat.cast_nonneg n))]; exact min_le_right _ _
    · by_cases hX : ‖X‖ ≤ ρ
      · simp only [Θn]; rw [Set.indicator_of_mem (by simpa using hX)]
      · have hX' : ρ < ‖X‖ := not_le.1 hX
        simp only [Θn]; rw [Set.indicator_of_notMem (by simpa using hX)]
        have := hΘ0 X hX'; rw [hΘ X hXb] at this
        rcases mul_eq_zero.1 this with h | h
        · simp [h]
        · simp [h]
    · simp only [Θn]; rw [Set.indicator_of_notMem (by simpa using hX)]
  have hL : ∀ V, ENNReal.ofReal (Ψ V) = ⨆ n : ℕ, ENNReal.ofReal (min (Ψ V) n) := by
    intro V
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (Ψ V)
    exact le_iSup_of_le n (le_of_eq (by rw [min_eq_left hn]))
  have hR : ∀ X, ENNReal.ofReal (Θ X) = ⨆ n : ℕ, ENNReal.ofReal (Θn n X) := by
    intro X
    rw [Lib.SUChart.chart_eq_indicator H hρ hΘ hΘ0]
    by_cases hX : X ∈ closedBall (0 : Lie N) ρ
    · simp only [Θn, Set.indicator_of_mem hX]
      have hJ := (H.J_pos X (hsub hX)).le
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hJ))
      obtain ⟨n, hn⟩ := exists_nat_ge (Ψ (expSU X))
      exact le_iSup_of_le n (le_of_eq (by rw [min_eq_left hn]))
    · simp [Θn, Set.indicator_of_notMem hX]
  simp_rw [hL, hR]
  rw [lintegral_iSup (fun n => (hΨm.min measurable_const).ennreal_ofReal) (fun a b hab V =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hab)))]
  rw [lintegral_iSup' (fun n => ?_) (Filter.Eventually.of_forall fun X a b hab => ?_)]
  · exact iSup_congr hn
  · refine ((aemeasurable_indicator_iff measurableSet_closedBall).2 ?_).ennreal_ofReal
    exact ((hΨm.comp Lib.SUChart.continuous_expSU.measurable).min measurable_const).aemeasurable.mul
      (hJc.aestronglyMeasurable measurableSet_closedBall).aemeasurable
  · simp only [Θn]
    by_cases hX : X ∈ closedBall (0 : Lie N) ρ
    · simp only [Set.indicator_of_mem hX]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (by exact_mod_cast hab)) (H.J_pos X (hsub hX)).le)
    · simp [Set.indicator_of_notMem hX]

end YMFlow.M2.Proofs.BypartsP
