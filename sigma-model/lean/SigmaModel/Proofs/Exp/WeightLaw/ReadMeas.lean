module

public import SigmaModel.Proofs.Exp.WeightLaw.TestPackage

/-! Sections of the measurable common test (L7080–7092). -/

public section

namespace SigmaModel.WeightLaw

open MeasureTheory

/-- A measurable joint test has measurable sections at every fixed output. -/
theorem measurable_section {P Q E : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    [MeasurableSpace E] {f : P × Q → E} (hf : Measurable f) (p : P) :
    Measurable (fun q => f (p,q)) :=
  hf.comp (measurable_const.prodMk measurable_id)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

theorem test_measurable_at (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (M : ℝ) (hTest : TestPackage X C M) (B : Finset G') (hB : X.selections.support C = B)
    (A : G' → Option Lattice) (V : Config G' n) :
    Measurable (X.integrand B C V A) := by
  rw [← hB]
  let f : Config G' n × Config G n → 𝕜 := fun p => X.integrand (X.selections.support C) C p.1 A p.2
  have hf : Measurable f := hTest.measurable A
  change Measurable (fun q => f (V,q))
  exact measurable_section hf V

end SigmaModel.WeightLaw
