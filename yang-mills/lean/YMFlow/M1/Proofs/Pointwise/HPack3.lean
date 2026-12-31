module

public import YMFlow.M1.Proofs.Pointwise.HPack2
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)] {α : Type} [MeasurableSpace α]

omit [DecidableEq R] in
/-- Along the curve `s ↦ exp(sA) U`, `H` is `C²` with second derivative at most `γ B ∑ ‖A_e‖²`. -/
theorem H_curve {H : Field R (SU N) → ℝ} {K : ℝ} (hK : 0 < K) (P : Measure α)
    [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 ≤ γ) {W : α → Link R → SU N}
    (hW : AEStronglyMeasurable (fun x e => ((W x e : SU N) : Lib.SUChart.Mat N)) P)
    (hH : ∀ V, Real.exp (-H V) = K * Lib.Haar.Gabs P γ W V) {Bm : ℝ}
    (hB : ∀ V : SU N, ‖iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N (V : Lib.SUChart.Mat N)) 0‖ ≤ Bm)
    (U : Field R (SU N)) (A : Field R (Lie N)) :
    ContDiff ℝ 2 (fun s : ℝ => H (expMul (s • A) U)) ∧
      ∀ s, iteratedDeriv 2 (fun s : ℝ => H (expMul (s • A) U)) s ≤
        γ * (Bm * ∑ e, ‖A e‖ ^ 2) := by
  have hM := aesm_matOf_Wu P hW U
  have hS := isSU_matOf (Wu W U)
  set A' : LI R → Lie N := fun e => A e.1 with hA'
  set Gc : ℝ → ℝ := fun s => ∫ x, gC γ A' (s, matOf (Wu W U) x) ∂P with hGc
  have hHs : (fun s : ℝ => H (expMul (s • A) U)) = fun s => -Real.log K - Real.log (Gc s) := by
    funext s
    exact energy_eq_log hK P hW hH (s • A) U
  obtain ⟨hcd, -⟩ := curve_integral P γ hM hS A'
  have hpos : ∀ s, 0 < Gc s := fun s => Phi_pos P γ hM hS (s • A')
  have hsum : ∑ e : LI R, ‖A' e‖ ^ 2 = ∑ e, ‖A e‖ ^ 2 :=
    Finset.sum_coe_sort Finset.univ (fun e => ‖A e‖ ^ 2)
  rw [hHs]
  refine ⟨contDiff_const.sub (contDiff_log_comp hcd hpos), fun s => ?_⟩
  rw [iteratedDeriv_const_sub (by norm_num), iteratedDeriv_neg]
  have h2 := iteratedDeriv_two_log_ge hcd hpos
    (κ := γ * (Bm * ∑ e : LI R, ‖A' e‖ ^ 2))
    (fun s => curve_second P hγ hM hS A' hB s) s
  rw [hsum] at h2
  linarith

end YMFlow.M1.Pointwise
