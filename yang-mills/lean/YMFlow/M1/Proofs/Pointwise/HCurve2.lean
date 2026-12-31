module

public import YMFlow.M1.Proofs.Pointwise.HCurve
public import YMFlow.M1.Proofs.Pointwise.CS
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Taylor.Taylor03

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] {α : Type} [MeasurableSpace α]

/-- `(s, M) ↦ exp(-γ ∑_e ρ(exp(s A_e) M_e))`. -/
noncomputable def gC (γ : ℝ) (A : ι → Lie N) (p : ℝ × (ι → Lib.SUChart.Mat N)) : ℝ :=
  gH N ι γ (p.1 • A, p.2)

theorem contDiff_gC (γ : ℝ) (A : ι → Lie N) : ContDiff ℝ ∞ (gC γ A) :=
  (contDiff_gH (N := N) (ι := ι) γ).comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)

/-- Smoothness and derivatives of `s ↦ ∫ exp(-γ ∑_e ρ(exp(s A_e) M_e(x))) dP(x)`. -/
theorem curve_integral (P : Measure α) [IsProbabilityMeasure P] (γ : ℝ) {M : α → ι → Lib.SUChart.Mat N}
    (hM : AEStronglyMeasurable M P) (hS : IsSU M) (A : ι → Lie N) :
    ContDiff ℝ 2 (fun s : ℝ => ∫ x, gC γ A (s, M x) ∂P) ∧
      ∀ s : ℝ, ∀ k ≤ 2, iteratedDeriv k (fun s : ℝ => ∫ x, gC γ A (s, M x) ∂P) s =
        ∫ x, iteratedDeriv k (fun s : ℝ => gC γ A (s, M x)) s ∂P := by
  have hg := contDiff_gC (N := N) (ι := ι) γ A
  have key : ∀ R : ℝ, ContDiffOn ℝ 2 (fun s : ℝ => ∫ x, gC γ A (s, M x) ∂P)
        (Metric.ball 0 R) ∧
      ∀ s ∈ Metric.ball (0 : ℝ) R, ∀ k ≤ 2,
        iteratedFDeriv ℝ k (fun s : ℝ => ∫ x, gC γ A (s, M x) ∂P) s =
          ∫ x, iteratedFDeriv ℝ k (fun s : ℝ => gC γ A (s, M x)) s ∂P := by
    intro R
    have h1 : ∀ x, ContDiff ℝ ∞ (fun s : ℝ => gC γ A (s, M x)) := fun x =>
      hg.comp (contDiff_id.prodMk contDiff_const)
    have h2 : ∀ k ≤ 2, ∀ a ∈ Metric.ball (0 : ℝ) R,
        AEStronglyMeasurable (fun x => iteratedFDeriv ℝ k (fun s : ℝ => gC γ A (s, M x)) a) P :=
      fun k _ a _ => aestronglyMeasurable_iteratedFDeriv_slice hg M hM k a
    have h3 : ∀ k ≤ 2, ∃ B, ∀ x, ∀ a ∈ Metric.ball (0 : ℝ) R,
        ‖iteratedFDeriv ℝ k (fun s : ℝ => gC γ A (s, M x)) a‖ ≤ B := by
      intro k _
      obtain ⟨B, hB⟩ := exists_bound_slice hg (isCompact_closedBall (0 : ℝ) R) k
      exact ⟨B, fun x a ha => hB (M x) (hS x) a (Metric.ball_subset_closedBall ha)⟩
    exact Lib.Taylor.param_contDiff ℝ P (Metric.ball 0 R) Metric.isOpen_ball 2 ℝ
      (fun s x => gC γ A (s, M x)) h1 h2 h3
  refine ⟨contDiff_iff_contDiffAt.2 fun s => ?_, fun s k hk => ?_⟩
  · have hs : s ∈ Metric.ball (0 : ℝ) (|s| + 1) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
    exact ((key (|s| + 1)).1.contDiffAt (Metric.isOpen_ball.mem_nhds hs))
  · have hs : s ∈ Metric.ball (0 : ℝ) (|s| + 1) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith
    rw [iteratedDeriv_eq_iteratedFDeriv, (key (|s| + 1)).2 s hs k hk]
    obtain ⟨B, hB⟩ := exists_bound_slice hg (isCompact_closedBall (0 : ℝ) (|s| + 1)) k
    have := integral_cmm_apply P (fun x => iteratedFDeriv ℝ k (fun s : ℝ => gC γ A (s, M x)) s)
      (aestronglyMeasurable_iteratedFDeriv_slice hg M hM k s) (B := B)
      (fun x => hB (M x) (hS x) s (Metric.ball_subset_closedBall hs)) (fun _ => 1)
    rw [this]
    rfl

end YMFlow.M1.Pointwise
