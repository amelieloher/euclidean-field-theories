module

public import Comparator.Relaxation.SolutionBasic
public import SigmaModel.Statements.Main2

/-! # Identification with the library statements -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SigmaModelComparator.Relaxation

private def LocalFun.toLibrary {ι : Type*} {n : ℕ} (F : LocalFun ι n) :
    SigmaModel.LocalFun ι n := ⟨F.sites, F.toFun, F.smooth⟩

private def LocalFun.ofLibrary {ι : Type*} {n : ℕ} (F : SigmaModel.LocalFun ι n) :
    LocalFun ι n := ⟨F.sites, F.toFun, F.smooth⟩

private theorem gradGraph_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) : gradGraph μ = SigmaModel.gradGraph μ := by
  unfold gradGraph SigmaModel.gradGraph
  congr 2
  ext p
  constructor
  · rintro ⟨F, h₁, h₂⟩
    exact ⟨F.toLibrary, h₁, h₂⟩
  · rintro ⟨F, h₁, h₂⟩
    exact ⟨LocalFun.ofLibrary F, h₁, h₂⟩

private theorem heat_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (t : ℝ) : heat μ t = SigmaModel.heat μ t := by
  unfold heat SigmaModel.heat
  have h := gradGraph_eq μ
  congr 1

private theorem gap_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) : gap μ = SigmaModel.gap μ := by
  unfold gap SigmaModel.gap
  simp only [gradGraph_eq]
  rfl

private theorem gapInv_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) : gapInv μ = SigmaModel.gapInv μ := by
  unfold gapInv SigmaModel.gapInv
  simp only [gradGraph_eq]
  rfl

private theorem corrHarmonic_eq {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (t : ℝ) (x y : ι) :
    corrHarmonic μ l t x y = SigmaModel.corrHarmonic μ l t x y := by
  unfold corrHarmonic SigmaModel.corrHarmonic
  simp only [heat_eq]
  rfl

private theorem isModelLaw_iff {n R : ℕ} {a β : ℝ} {μ : Measure (Config (Site R R) n)} :
    IsModelLaw n a β R μ ↔ SigmaModel.IsModelLaw n a β R μ := by
  constructor
  · intro h
    cases h with
    | torus R h₃ hR => exact SigmaModel.IsModelLaw.torus R h₃ hR
    | plane μ h => exact SigmaModel.IsModelLaw.plane μ h
  · intro h
    cases h with
    | torus R h₃ hR => exact IsModelLaw.torus R h₃ hR
    | plane μ h => exact IsModelLaw.plane μ h

private theorem isCentredOn_iff {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} {A : Finset ι} {p : WithLp 2 (FunL2 μ × FormL2 μ)} :
    IsCentredOn μ A p ↔ SigmaModel.IsCentredOn μ A p := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩
  · exact ⟨gradGraph_eq μ ▸ h₁, h₂, h₃⟩
  · exact ⟨(gradGraph_eq μ).symm ▸ h₁, h₂, h₃⟩

private theorem isGradientInverse_iff {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (z : ℝ) (V X : FormL2 μ) :
    IsGradientInverse μ z V X ↔ SigmaModel.IsGradientInverse μ z V X := by
  unfold IsGradientInverse SigmaModel.IsGradientInverse
  simp only [gradGraph_eq]

private theorem isInvariantTest_iff {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) (A : Finset ι) (p : WithLp 2 (FunL2 μ × FormL2 μ)) :
    IsInvariantTest μ A p ↔ SigmaModel.IsInvariantTest μ A p := by
  constructor
  · rintro ⟨F, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨F.toLibrary, h₁, h₂, h₃, h₄, h₅, h₆⟩
  · rintro ⟨F, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨LocalFun.ofLibrary F, h₁, h₂, h₃, h₄, h₅, h₆⟩

theorem theoremGap_iff : TheoremGap ↔ SigmaModel.TheoremGap.Stmt := by
  unfold TheoremGap SigmaModel.TheoremGap.Stmt
  simp only [isModelLaw_iff, gap_eq, gapInv_eq]
  rfl

theorem theoremRange_iff : TheoremRange ↔ SigmaModel.TheoremRange.Stmt := by
  unfold TheoremRange SigmaModel.TheoremRange.Stmt
  simp only [isModelLaw_iff, gradGraph_eq, isGradientInverse_iff, isCentredOn_iff, isInvariantTest_iff]
  rfl

theorem theoremTime_iff : TheoremTime ↔ SigmaModel.TheoremTime.Stmt := by
  unfold TheoremTime SigmaModel.TheoremTime.Stmt
  simp only [isModelLaw_iff, corrHarmonic_eq]
  rfl

end SigmaModelComparator.Relaxation
