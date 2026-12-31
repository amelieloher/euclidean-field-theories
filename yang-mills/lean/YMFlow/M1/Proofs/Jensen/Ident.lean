module

public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import YMFlow.Lib.Misc.Misc07

/-!
# Jensen: the identity (Statement 6.9, first part)

`‖𝓔_{U_{m+1}}[X]‖_{1,𝒰} = P[𝒰]⁻¹ E[X 1_𝒰]` from Statement 6.7(a), and the finiteness on `𝒰`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Jensen

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The tower property: `E[𝓔_V[X] 1_𝒰] = E[X 1_𝒰]`. -/
theorem lintegral_cond_eq (hC : CondLaw.Stmt N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    {𝒰 : Set (F.Coarse m)} (h𝒰 : MeasurableSet 𝒰)
    (X : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞) (hX : Measurable X) :
    ∫⁻ V in 𝒰, F.condAvgNN m hm1 (fun q => X (q, V)) V ∂(F.law (m + 1) hm1) =
      ∫⁻ p in Prod.snd ⁻¹' 𝒰, X p ∂(F.fullJoint m hm1) := by
  have hA := (hC.1 F m hm1).2.2.2.1
  obtain ⟨-, h2⟩ := hA ((Prod.snd ⁻¹' 𝒰).indicator X) (hX.indicator (measurable_snd h𝒰))
  rw [← lintegral_indicator (measurable_snd h𝒰), h2, ← lintegral_indicator h𝒰]
  refine lintegral_congr fun V => ?_
  by_cases hV : V ∈ 𝒰
  · simp [Flow.condAvgNN, hV]
  · simp [hV]

/-- `V ↦ 𝓔_V[X(·, V)]` is Borel. -/
theorem measurable_condAvgNN (hC : CondLaw.Stmt N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (X : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞) (hX : Measurable X) :
    Measurable fun V => F.condAvgNN m hm1 (fun q => X (q, V)) V :=
  ((hC.1 F m hm1).2.2.2.1 X hX).1

/-- The identity of Statement 6.9. -/
theorem identity (hC : CondLaw.Stmt N ε K) : Jensen.Identity N ε K := by
  intro c₁ χ₀ D F m hm1 S X hX
  refine ⟨?_, fun hfin => ?_⟩
  · unfold EventSetting.mean1U
    rw [lintegral_cond_eq hC F m hm1 S.𝒰_meas X hX]
  · rw [← lintegral_cond_eq hC F m hm1 S.𝒰_meas X hX] at hfin
    have hm := measurable_condAvgNN hC F m hm1 X hX
    have := ae_lt_top hm hfin
    rw [ae_restrict_iff' S.𝒰_meas] at this
    filter_upwards [this] with V hV hV𝒰 using (hV hV𝒰).ne

/-- `(U_m, U_{m+1})` has the law `jointLaw`. -/
theorem fullJoint_map_pair (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    (F.fullJoint m hm1).map (fun p => (p.1.1, p.2)) = F.jointLaw m hm1 := by
  rw [Flow.fullJoint, Measure.map_map (by fun_prop) (Lib.Misc.measurable_phi F m hm1)]
  rfl

/-- `P[𝒰]` is finite and at least `exp(-(log α)^D)`. -/
theorem le_law_𝒰 {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
    (S : EventSetting F m hm1 c₁ χ₀ D) :
    F.law (m + 1) hm1 S.𝒰 ≠ ⊤ ∧
      ENNReal.ofReal (Real.exp (-(Real.log (F.βs m) ^ D))) ≤ F.law (m + 1) hm1 S.𝒰 := by
  have hne : F.law (m + 1) hm1 S.𝒰 ≠ ⊤ := by
    intro h
    have := S.prob
    rw [h, ENNReal.toReal_top] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  exact ⟨hne, (ENNReal.ofReal_le_iff_le_toReal hne).2 S.prob⟩

end YMFlow.M1.Jensen
