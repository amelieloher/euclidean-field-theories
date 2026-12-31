module

public import YMFlow.M1.Proofs.Legendre.Pointwise
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Torus.Torus06

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace YMFlow.M1.Legendre

open YMFlow

theorem integral_fm (g : (Dir → ℝ) → ℝ) :
    ∫ k, g k ∂fourierMeasure = ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, g k := by
  unfold fourierMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem integrable_fm_iff (g : (Dir → ℝ) → ℝ) :
    Integrable g fourierMeasure ↔ IntegrableOn g kbox := by
  unfold fourierMeasure IntegrableOn
  exact integrable_smul_measure (by simp; positivity) (by simp)

theorem ae_good (L : Facts.LaplacianStmt) : ∀ᵐ k ∂fourierMeasure, k ∈ kbox ∧ hvec k ≠ 0 := by
  unfold fourierMeasure
  refine Measure.ae_smul_measure ?_ _
  have h1 : ∀ᵐ k ∂(volume.restrict kbox), k ∈ kbox := ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ k ∂(volume : Measure (Dir → ℝ)), k ∉ ({0} : Set (Dir → ℝ)) :=
    (Set.countable_singleton 0).ae_notMem _
  filter_upwards [h1, ae_restrict_of_ae h2] with k hk hk0
  exact ⟨hk, hvec_ne_of_hsq_pos (L.2.2.2 k hk hk0).1⟩

theorem kbox_symm : (fun k : Dir → ℝ => -k) ⁻¹' kbox = kbox := by
  ext k
  simp only [kbox, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.neg_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, fun i => ?_⟩ <;> linarith [h1 i, h2 i]

theorem neg_mp : MeasurePreserving (fun k : Dir → ℝ => -k) fourierMeasure fourierMeasure := by
  have := (Measure.measurePreserving_neg (volume : Measure (Dir → ℝ))).restrict_preimage
    (measurableSet_Icc (a := fun _ : Dir => -Real.pi) (b := fun _ => Real.pi))
  rw [show (fun k : Dir → ℝ => -k) ⁻¹' Set.Icc (fun _ : Dir => -Real.pi) (fun _ => Real.pi) = kbox
    from kbox_symm] at this
  unfold fourierMeasure
  exact this.smul_measure _

end YMFlow.M1.Legendre
