module

public import KPZ.Statements.Sec11.LimitSteps
public import KPZ.Statements.Sec11.Kernels
public import KPZ.Statements.Sec10.Stationary
import KPZ.Proofs.Sec11.LimitHeights.Sequence
import KPZ.Proofs.Sec11.LimitHeights.Update

/-! The estimates for the prelimit stationary heights in Step 1 of the proof of Theorem 11.1. -/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace KPZ.Foundations

open LimitHeights

theorem scaled_height_estimates_holds_of (h1 : KPZ.StationaryHeightBounds.Stmt)
    (h2 : KPZ.scaled_kernel_estimates.Stmt) : KPZ.Foundations.scaled_height_estimates.Stmt := by
  intro η Cw δ cStar G hw hg p hp
  obtain ⟨C, hC, hb⟩ := sequence_bounds h1 hw hg hp
  refine ⟨C, hC, fun S hS => ?_⟩
  obtain ⟨hwgt, hpoint, hspace, htime⟩ := hb S hS
  refine ⟨?_, hpoint, ?_, ?_, ?_⟩
  · intro s
    have hh := hwgt (fun _ => s)
    have he (n : ℕ) : spatialWeight (S n) s 0 1 = fun (ω : (S n).Ω) =>
        ⨆ x : Plane, ENNReal.ofReal
          (|(S n).heightSlice s ω x - (S n).heightSlice s ω 0| / (1 + ‖x‖) ^ (9 / 10 : ℝ)) := by
      funext ω
      simp only [spatialWeight, sub_zero, one_mul]
    simp only [he] at hh
    exact ⟨hh.mono fun _ h => h.1, limsup_le_of_le (h := hh.mono fun _ h => h.2)⟩
  · intro M s τ hM hτ hτ₁
    have hh := hspace M τ (fun _ => s) hM hτ hτ₁
    exact ⟨hh.mono fun _ h => h.1, limsup_le_of_le (h := hh.mono fun _ h => h.2)⟩
  · intro M s t hM hst hts
    have hτ : 0 < t - s := sub_pos.mpr hst
    have hτ₁ : t - s ≤ 1 := by linarith
    have hh := htime M (t - s) (fun _ => s) (fun _ => t) hM hτ hτ₁
      (Eventually.of_forall fun _ => ⟨hst, le_rfl⟩)
    exact ⟨hh.mono fun _ h => h.1, limsup_le_of_le (h := hh.mono fun _ h => h.2)⟩
  · intro M s t hM hst
    exact stationary_update h1 h2 hw hg hS hM hst

end KPZ.Foundations
