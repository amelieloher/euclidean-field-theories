module

public import SigmaModel.Defs.Exp.Step
public import SigmaModel.Statements.Bg.Gauss.SphereChart

/-!
# Free-spin chart (p.exp.product/identity, L1421–L1425, L1433–L1435, L1494–L1499)

The area law on the principal graph chart is pulled back before changing to Gaussian noise.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

/-- Product of the area measures pulled back to the free tangent balls (L1421–L1425). -/
noncomputable def StepOn.chartMeasure :
    Measure ((x : X.free B m) → Bg.SpinTangent (X.parent V x)) :=
  Measure.pi fun x =>
    ((volume : Measure (Bg.SpinTangent (X.parent V x))).restrict (Metric.ball 0 1)).withDensity
      (fun z => ((volume : Measure (Amb n)).toSphere Set.univ)⁻¹ *
        ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)

open Classical in
/-- Combine fixed spins with free graph coordinates (L1315, L1421–L1425).
The pullback law is concentrated on the principal branch. -/
noncomputable def StepOn.chartConfig (η : Config (X.fixed B m) n)
    (ξ : (x : X.free B m) → Bg.SpinTangent (X.parent V x)) : Config G n :=
  fun x => if h : x ∈ X.free B m then chartSpin (X.parent V x) (ξ ⟨x, h⟩ : Amb n)
    else X.withFixed B m V η x

end SigmaModel
