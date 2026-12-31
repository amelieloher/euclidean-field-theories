module

public import Comparator.Dynamics.SolutionBasic
import Phi44Eps.Proofs.Main.TheoremA1.Main
import Phi44Eps.Proofs.Main.TheoremF.Main
import Phi44Eps.Proofs.Main.TheoremG.Main
import Phi44Eps.Proofs.Main.TheoremH.Main

/-!
# Proof of the Dynamics challenge

The copied definitions unfold to those of the library, except for the structures, which are matched field by field. Then each copied statement is the library's statement, and the
library proves it.
-/

namespace Phi44EpsComparator.Dynamics

open MeasureTheory
open scoped ENNReal NNReal

private theorem criticalObjectsWellDefined_iff (ε : ℝ) (g : ℝ≥0∞) : CriticalObjectsWellDefined ε g ↔ Phi44Eps.CriticalObjectsWellDefined ε g := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem mobilityExponentWellDefined_iff (ε : ℝ) : MobilityExponentWellDefined ε ↔ Phi44Eps.MobilityExponentWellDefined ε := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
  · exact ⟨(criticalObjectsWellDefined_iff ε 1).1 h1, h2, h3, h4, h5, h6⟩
  · exact ⟨(criticalObjectsWellDefined_iff ε 1).2 h1, h2, h3, h4, h5, h6⟩

section Processes

variable {X Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

private theorem isStationaryProcess_iff (φ : ℝ≥0 → Ω → E) (P : Measure Ω) : IsStationaryProcess φ P ↔ Phi44Eps.IsStationaryProcess φ P := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

private theorem isReversibleProcess_iff (φ : ℝ≥0 → Ω → E) (P : Measure Ω) : IsReversibleProcess φ P ↔ Phi44Eps.IsReversibleProcess φ P := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

private theorem isSiteNoise_iff (W : X → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : IsSiteNoise W P ↔ Phi44Eps.IsSiteNoise W P := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

private theorem isNoiseWithInitialField_iff (μ : Measure (X → ℝ)) (W : X → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → X → ℝ) (P : Measure Ω) :
    IsNoiseWithInitialField μ W φ₀ P ↔ Phi44Eps.IsNoiseWithInitialField μ W φ₀ P := by
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨(isSiteNoise_iff W P).1 h1, h2, h3⟩
  · exact ⟨(isSiteNoise_iff W P).2 h1, h2, h3⟩

private theorem isLangevinPath_iff (A : X → X → ℝ) (m g : ℝ) (w : X → ℝ≥0 → ℝ) (u : ℝ≥0 → X → ℝ) :
    IsLangevinPath A m g w u ↔ Phi44Eps.IsLangevinPath A m g w u := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, h3⟩

private theorem isLangevinSolution_iff (A : X → X → ℝ) (m g : ℝ) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) :
    IsLangevinSolution A m g W φ P ↔ Phi44Eps.IsLangevinSolution A m g W φ P := by
  unfold IsLangevinSolution Phi44Eps.IsLangevinSolution
  simp only [isLangevinPath_iff]
  exact Iff.rfl

private theorem isLangevinFrom_iff (A : X → X → ℝ) (m g : ℝ) (μ : Measure (X → ℝ)) (W : X → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → X → ℝ) (P : Measure Ω) :
    IsLangevinFrom A m g μ W φ P ↔ Phi44Eps.IsLangevinFrom A m g μ W φ P := by
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨(isNoiseWithInitialField_iff _ _ _ _).1 h1, (isLangevinSolution_iff _ _ _ _ _ _).1 h2⟩
  · exact ⟨(isNoiseWithInitialField_iff _ _ _ _).2 h1, (isLangevinSolution_iff _ _ _ _ _ _).2 h2⟩

private theorem isLangevinPathLaw_iff {Y : Type*} (A : X → X → ℝ) (m g : ℝ) (μ : Measure (X → ℝ)) (π : (X → ℝ) → Y → ℝ) (Q : Measure C(ℝ≥0, Y → ℝ)) :
    IsLangevinPathLaw A m g μ π Q ↔ Phi44Eps.IsLangevinPathLaw A m g μ π Q := by
  unfold IsLangevinPathLaw Phi44Eps.IsLangevinPathLaw
  simp only [isLangevinFrom_iff]
  exact Iff.rfl

private theorem isTorusDynamicsLaw_iff (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) [NeZero n] (Q : Measure C(ℝ≥0, Field)) :
    IsTorusDynamicsLaw ε g lam n Q ↔ Phi44Eps.IsTorusDynamicsLaw ε g lam n Q :=
  isLangevinPathLaw_iff _ _ _ _ _ _

private theorem isCriticalDynamics_iff (ε : ℝ) (g : ℝ≥0∞) (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) :
    IsCriticalDynamics ε g W φ P ↔ Phi44Eps.IsCriticalDynamics ε g W φ P :=
  isLangevinFrom_iff _ _ _ _ _ _ _

private theorem hasMobility_iff (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (κ : ℝ) : HasMobility φ P κ ↔ Phi44Eps.HasMobility φ P κ := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem hasPacketCorr_iff (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) : HasPacketCorr φ P v ↔ Phi44Eps.HasPacketCorr φ P v := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

private theorem isHalfTime_iff (φ : ℝ≥0 → Ω → Field) (P : Measure Ω) (v : Field) (τ : ℝ) : IsHalfTime φ P v τ ↔ Phi44Eps.IsHalfTime φ P v τ := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, h3⟩

end Processes

/-- The same profile in the library. -/
private def toLib (ψ : PacketProfile) : Phi44Eps.PacketProfile := ⟨ψ.1, ψ.2, ψ.3, ψ.4, ψ.5⟩

private theorem theoremF_iff : TheoremF ↔ Phi44Eps.CriticalDynamics.Stmt := by
  unfold TheoremF Phi44Eps.CriticalDynamics.Stmt
  simp only [criticalObjectsWellDefined_iff, isNoiseWithInitialField_iff, isTorusDynamicsLaw_iff, isLangevinSolution_iff, isStationaryProcess_iff, isReversibleProcess_iff,
    hasMobility_iff]
  exact Iff.rfl

private theorem theoremG_of (h : Phi44Eps.DynamicExponentExists.Stmt) : TheoremG := by
  unfold TheoremG
  simp only [criticalObjectsWellDefined_iff, mobilityExponentWellDefined_iff, isCriticalDynamics_iff, hasMobility_iff, hasPacketCorr_iff, isHalfTime_iff]
  obtain ⟨ε₁, hε₁, h⟩ := h
  refine ⟨ε₁, hε₁, fun ε hε => ⟨(h ε hε).1, fun g hg hg' => ⟨((h ε hε).2 g hg hg').1, ((h ε hε).2 g hg hg').2.1, fun Ω _ P _ W φ hφ => ?_⟩⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := ((h ε hε).2 g hg hg').2.2 Ω P W φ hφ
  exact ⟨h1, h2, h3, fun ψ => h4 (toLib ψ)⟩

private theorem theoremH_iff : TheoremH ↔ Phi44Eps.DynamicExponentValue.Stmt := by
  unfold TheoremH Phi44Eps.DynamicExponentValue.Stmt
  simp only [mobilityExponentWellDefined_iff]
  exact Iff.rfl

private theorem theoremA1_of (h : Phi44Eps.HeatBathExponents.Stmt) : TheoremA1 := by
  unfold TheoremA1
  simp only [criticalObjectsWellDefined_iff, mobilityExponentWellDefined_iff]
  obtain ⟨ε₁, hε₁, h⟩ := h
  refine ⟨ε₁, hε₁, fun ε hε => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h ε hε
  exact ⟨h1, h2, h3, h4, h5, fun ψ => h6 (toLib ψ)⟩

/-- Theorems F, G, H and A.1 of Armstrong and Loher, in that order. -/
public theorem main : TheoremF ∧ TheoremG ∧ TheoremH ∧ TheoremA1 :=
  ⟨theoremF_iff.2 Phi44Eps.Proofs.criticalDynamics, theoremG_of Phi44Eps.Proofs.dynamicExponentExists, theoremH_iff.2 Phi44Eps.Proofs.dynamicExponentValue,
    theoremA1_of Phi44Eps.Proofs.heatBathExponents⟩

end Phi44EpsComparator.Dynamics
