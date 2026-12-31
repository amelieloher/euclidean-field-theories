module

public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientGraph
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Proofs.Bg.Forms.Core.Proof
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-! # Generator core for complex scalar field tests, L8186. -/

public section

open MeasureTheory
open SigmaModel.Bg.Penalty

namespace SigmaModel.FieldCouplingProof

open Bg FormCalc

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}

noncomputable section

/-- Restriction of a smooth zero-form to the scalar L² carrier. -/
def smoothScalarClass (μ : Measure (Config ι n)) (a : Smooth ℂ ι n 0) : FunL2 μ :=
  functionIso.symm (cls μ a.val)

/-- Generator of a smooth zero-form in the same scalar L² carrier. -/
def smoothScalarGenerator (U : (ι → Amb n) → ℝ) (a : Smooth ℂ ι n 0) :
    FunL2 (expLaw U) :=
  functionIso.symm (cls (expLaw U) ((a.d (fun _ => 1)).codiff U (fun _ => 1)))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem smoothScalarClass_ae (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (a : Smooth ℂ ι n 0) :
    (smoothScalarClass μ a : Config ι n → ℂ) =ᵐ[μ] fun q => smoothScalar a (ambient q) := by
  have hf := functionIso_ae (smoothScalarClass μ a)
  have h := (SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 μ
  have he : functionIso (smoothScalarClass μ a) = cls μ a.val := by
    simp [smoothScalarClass]
  rw [he] at hf
  filter_upwards [hf, h.1] with q hq ha
  let I : Idx ι n 0 := fun i => i.elim0
  rw [← hq I, ha, smoothScalar_val]

/-- The degree-zero exterior generator and the scalar gradient generator
agree on a smooth test. -/
theorem smoothScalar_isGenerator (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) [IsFiniteMeasure (expLaw U)]
    (a : Smooth ℂ ι n 0) :
    Spectrum.IsGenerator (gradGraph (expLaw U)) (smoothScalarClass (expLaw U) a)
      (smoothScalarGenerator U a) := by
  let T := cls (expLaw U) (a.ext (fun _ => 1))
  refine ⟨siteEmbedding T, (gradient_mem_iff _ _).mpr ⟨T, rfl, ?_⟩, ?_⟩
  · simp only [smoothScalarClass, LinearIsometryEquiv.apply_symm_apply, T]
    exact ((SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 (expLaw U)).2.2
  · apply (gradient_adjoint_iff _ _).mpr
    simp only [smoothScalarGenerator, LinearIsometryEquiv.apply_symm_apply]
    simpa only [Smooth.val_d, T] using
      (SmoothFormCodiff.proof ℂ ι n 0 U hU (fun _ => 1) (a.d (fun _ => 1))).2

/-- The graph approximation needed to choose the coefficients of the time
polynomial in FieldGraphTimeApprox. -/
theorem scalar_generator_core (hn : 2 ≤ n) (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) [IsFiniteMeasure (expLaw U)]
    (f g : FunL2 (expLaw U)) (hg : Spectrum.IsGenerator (gradGraph (expLaw U)) f g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Smooth ℂ ι n 0,
      ‖f - smoothScalarClass (expLaw U) a‖ < ε ∧ ‖g - smoothScalarGenerator U a‖ < ε := by
  obtain ⟨d, hd, ha⟩ := hg
  obtain ⟨T, rfl, hT⟩ := (gradient_mem_iff _ _).mp hd
  have hAdj := (gradient_adjoint_iff T g).mp ha
  obtain ⟨a, hfa, _, hga⟩ :=
    GeneratorCore.proof ℂ ι n 0 hn U hU (fun _ => 1) (functionIso f) (functionIso g) T
      hT hAdj ε hε
  refine ⟨a, ?_, ?_⟩
  · rw [← functionIso.norm_map, map_sub]
    simpa [smoothScalarClass] using hfa
  · rw [← functionIso.norm_map, map_sub]
    simpa [smoothScalarGenerator] using hga

end

end SigmaModel.FieldCouplingProof
