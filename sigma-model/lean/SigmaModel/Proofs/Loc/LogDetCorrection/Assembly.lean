module

public import SigmaModel.Proofs.Loc.LogDetCorrection.Correction
public import SigmaModel.Proofs.Loc.LogDet.LaplaceLogDet
public import SigmaModel.Proofs.Loc.LogDet.ShapeSeries
public import SigmaModel.Statements.Loc.Assembly
public import SigmaModel.Statements.Loc.PinnedPressure

/-! `LocLogDet.Stmt` (L3134-L3150) and `LocLogDetSquare.Stmt` (L3196-L3198). -/

public section

namespace SigmaModel

theorem LocLogDet.proof : LocLogDet.Stmt :=
  locDeterminantAssembly LocShapeSeries.proof LocLaplaceLogDet.proof LocLogDetCorrection.proof

theorem LocLogDetSquare.proof : LocLogDetSquare.Stmt := by
  intro F
  have h := LocLogDet.proof.2
  obtain ⟨C, hC, hdet⟩ := h F 1 1 zero_lt_one le_rfl
  refine ⟨C + |locRectShape 1|, add_pos_of_pos_of_nonneg hC (abs_nonneg _), ?_⟩
  intro κ hκ v _ hv
  have hv₀ : 0 < (v : ℝ) := by exact_mod_cast NeZero.pos v
  have hratio : (v : ℝ) / v = 1 := div_self hv₀.ne'
  have hasp : LocAspect 1 1 v v := by
    unfold LocAspect
    rw [hratio]
    exact ⟨le_rfl, le_rfl⟩
  have hbound := (hdet κ hκ).2 v v hv hv hasp
  rw [hratio, ← pow_two] at hbound
  have hv₁ : 1 ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
  let x := locReducedLog κ v v - (v : ℝ) ^ 2 * locAverageLog κ - 2 * Real.log v
  change |x| ≤ _
  calc
    _ = |x - locRectShape 1 + locRectShape 1| := by rw [sub_add_cancel]
    _ ≤ |x - locRectShape 1| + |locRectShape 1| := abs_add_le _ _
    _ ≤ C / (v : ℝ) ^ 2 + |locRectShape 1| := add_le_add hbound le_rfl
    _ ≤ _ := add_le_add (div_le_self hC.le (one_le_pow₀ hv₁)) le_rfl

end SigmaModel
