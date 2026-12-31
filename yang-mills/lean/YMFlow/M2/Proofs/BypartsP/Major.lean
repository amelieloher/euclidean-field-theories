module

public import YMFlow.M2.Proofs.BypartsP.NearLink
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.Energy
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Majorant.Majorant03
public import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Taylor.Taylor01

/-!
# BypartsP, helper: the majorant of one near link

At `U' = g'U` with `V ∈ 𝒰` and `e'` a link of `bY`: the annulus `L₇ < |Â_{e'}| ≤ 2L₇` lies in the bad
event, `χ ≤ 1`, and `|∇(H-S)(U')_{e'}| = |∇(H - S)(U)_{e'}|` (gauge invariance). Copied from M1
`Byparts.Major` with the gap `H - S` in place of `Υ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem gaugeInv_gap {hm : F.Def m} (hH : GaugeInv (F.energyAt m hm)) :
    GaugeInv (SmoothEnergy.gap F m hm) := fun g U => by
  simp only [SmoothEnergy.gap, Lib.Majorant.gaugeInv_S F m hm g U, hH g U]

/-- **The majorant of one near link.** -/
theorem GI_major (S : EventSetting F m hm1 c₁ χ₀ D) (hχ : CutoffSpec χ₀) {Fb Cχ η CL : ℝ}
    (hFb : 0 ≤ Fb) (hCχ : 0 ≤ Cχ)
    (hη : 0 ≤ η) (hCL : 0 ≤ CL) (hH : GaugeInv (F.energyAt m hm1.prev)) (V : F.Coarse m)
    (hV : V ∈ S.𝒰) (e' : Link (Torus (F.side m)))
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') (U : F.Fine m) :
    ENNReal.ofReal (Lib.Graphs.GI S (SmoothEnergy.gap F m hm1.prev) e' Fb Cχ η CL (Lib.Misc.Uprime S V U)) ≤
      ENNReal.ofReal (Fb * Cχ) * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (U, V) +
        ENNReal.ofReal (Fb * η) + ENNReal.ofReal (Fb * S.s * CL) *
          ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) U e'‖ₑ := by
  have hs := (Lib.Graphs.s_pos S).le
  set I := {U : F.Fine m | Lib.Misc.L7 S < ‖Lib.Misc.Ahat S U e'‖ ∧ ‖Lib.Misc.Ahat S U e'‖ ≤ 2 * Lib.Misc.L7 S}.indicator
    (1 : F.Fine m → ℝ) (Lib.Misc.Uprime S V U) with hI_def
  set g := ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) U e'‖
  have hg : ‖lieGrad (SmoothEnergy.gap F m hm1.prev) (Lib.Misc.Uprime S V U) e'‖ = g := by
    rw [Lib.Misc.Uprime, Lib.Taylor.norm_lieGrad_gaugeAct (gaugeInv_gap hH)]
    rfl
  have hI0 : 0 ≤ I := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hI1 : I ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have hI : ENNReal.ofReal (Fb * Cχ * I) ≤
      ENNReal.ofReal (Fb * Cχ) * S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (U, V) := by
    by_cases hb : (U, V) ∈ S.bad
    · rw [Set.indicator_of_mem hb, mul_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hFb hCχ])
    · rw [Set.indicator_of_notMem hb, mul_zero]
      have : I = 0 := Set.indicator_of_notMem (fun h => hb ⟨hV, e', he', h.1⟩) _
      simp [this]
  have hchi := Lib.Graphs.chiHat_le_one S hχ (Lib.Misc.Uprime S V U)
  have hchi0 := Lib.Graphs.chiHat_nonneg S hχ (Lib.Misc.Uprime S V U)
  have h2 : Fb * Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V U) * (η + S.s * CL * g) ≤ Fb * η + Fb * S.s * CL * g := by
    have : 0 ≤ η + S.s * CL * g := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hchi (mul_nonneg hFb this)]
  have hGI : Lib.Graphs.GI S (SmoothEnergy.gap F m hm1.prev) e' Fb Cχ η CL (Lib.Misc.Uprime S V U) ≤
      Fb * Cχ * I + (Fb * η + Fb * S.s * CL * g) := by
    unfold Lib.Graphs.GI; rw [hg, ← hI_def]; linarith
  calc ENNReal.ofReal (Lib.Graphs.GI S (SmoothEnergy.gap F m hm1.prev) e' Fb Cχ η CL (Lib.Misc.Uprime S V U))
      ≤ ENNReal.ofReal (Fb * Cχ * I + (Fb * η + Fb * S.s * CL * g)) := ENNReal.ofReal_le_ofReal hGI
    _ = ENNReal.ofReal (Fb * Cχ * I) + (ENNReal.ofReal (Fb * η) +
          ENNReal.ofReal (Fb * S.s * CL) * ENNReal.ofReal g) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := Fb * S.s * CL) (by positivity)]
    _ ≤ _ := by
        rw [ofReal_norm, ← add_assoc]
        gcongr

end YMFlow.M2.Proofs.BypartsP
