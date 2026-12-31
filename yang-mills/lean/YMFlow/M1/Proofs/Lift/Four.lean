module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Lift.L1
public import YMFlow.Lib.Torus.Torus06

/-!
# Lift: bounded functions on the cube are Fourier series of `ℓ²` sequences (helper of Lift)

From the unitarity of `FT : ℓ²(ℤ⁴) → L²` onto and the inversion formula of Fact 2.1: a bounded
measurable `Φ` on `[-π,π]⁴` is the transform of a square summable `a`, and
`a(x) = (2π)⁻⁴ ∫ Φ e^{ik·x}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow MeasureTheory

theorem fourierMeasure_eq : fourierMeasure = ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) •
    volume.restrict kbox := rfl

theorem integral_fourierMeasure (f : (Dir → ℝ) → ℂ) :
    ∫ k, f k ∂fourierMeasure = (((2 * Real.pi) ^ 4)⁻¹ : ℝ) • ∫ k in kbox, f k := by
  rw [fourierMeasure_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

theorem exists_seq (hF : Facts.Fourier.Stmt) (Φ : (Dir → ℝ) → ℂ)
    (hm : AEStronglyMeasurable Φ (volume.restrict kbox)) (M : ℝ) (hb : ∀ k ∈ kbox, ‖Φ k‖ ≤ M) :
    ∃ a : FourierSeq, ∀ x, a x = ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) * ∫ k in kbox, Φ k * ewave k x := by
  obtain ⟨FT, -, -, hinv, -⟩ := hF
  have hbd : ∀ᵐ k ∂fourierMeasure, ‖Φ k‖ ≤ M := by
    rw [fourierMeasure_eq]
    exact Measure.ae_smul_measure (ae_restrict_of_forall_mem measurableSet_Icc hb) _
  have hmem : MemLp Φ 2 fourierMeasure :=
    MemLp.of_bound (hm.smul_measure _) M hbd
  refine ⟨FT.symm (hmem.toLp Φ), fun x => ?_⟩
  have h1 := (hinv (FT.symm (hmem.toLp Φ)) x).2
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  rw [h1]
  have h2 : ∫ k, (hmem.toLp Φ : (Dir → ℝ) → ℂ) k * ewave k x ∂fourierMeasure =
      ∫ k, Φ k * ewave k x ∂fourierMeasure :=
    integral_congr_ae ((MemLp.coeFn_toLp hmem).mono fun k hk => by simp only [hk])
  rw [h2, integral_fourierMeasure]
  simp [Complex.real_smul]

end YMFlow.M1.Lift

end
