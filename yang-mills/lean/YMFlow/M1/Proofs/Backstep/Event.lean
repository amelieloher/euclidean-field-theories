module
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Local
public import YMFlow.Lib.Misc.PJ1

/-!
# Backstep, helper: the event `𝒰` and the coarse field `B(V)` (Step 2 of the note)

On `𝒰`, if `|B_{m'+1}(V)| ≤ M < β'^{1/2}`, then on the links of the cube `(g_V V)_e` is in the log chart
with `|log (g_V V)_e| ≤ M β'^{-1/2}`; and `|B(V)| ≤ (log α)^D` everywhere.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N : ℕ}

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem norm_Bfld_le (S : EventSetting F m hm1 c₁ χ₀ D) (hα : 0 < F.βs m)
    (hL : 0 ≤ Real.log (F.βs m))
    (V : F.Coarse m) (f : Link (Torus (F.side (m + 1)))) :
    ‖S.Bfld V f‖ ≤ Real.log (F.βs m) ^ D := by
  classical
  have hs : 0 < S.s := Real.rpow_pos_of_pos hα _
  unfold EventSetting.Bfld
  split_ifs with h
  · have h2 := (S.event V h.1 f h.2).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    calc S.s⁻¹ * _ ≤ S.s⁻¹ * (S.s * Real.log (F.βs m) ^ D) := by gcongr; exact h2
      _ = _ := by field_simp
  · rw [norm_zero]
    exact Real.rpow_nonneg hL _

end YMFlow.M1.Backstep
