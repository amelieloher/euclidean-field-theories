module

public import SigmaModel.Proofs.Exp.Components.WeightLocal
public import SigmaModel.Proofs.Exp.WeightLaw.CommonWeight
public import SigmaModel.Proofs.Exp.IntegralBase.ChoiceIntegral

/-! # Locality in the output spins of the mixed-law weight (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

open Bg.Polymer ExpMarginals ExpRegion ExpComponents MeasureTheory Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The same finite output support suffices when sampling and the physical factors
come from different data on the same geometry. -/
theorem mixed_output_eq (X : StepOn 𝕜 n G G') (O' : StepOps Lattice Lattice)
    (S' : StepGeometry) (a' : PolyCoef) (C : Finset (StepLabel G G'))
    (V W : Config G' n) (hX : OutputContext X C V W)
    {d : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T d X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ) :
    let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O', S := S', poly := a'},
      X.T,X.T',X.F,X.K⟩
    OutputContext Y C V W →
    X.weightWith Y C V = X.weightWith Y C W := by
  classical
  intro Y hY
  let B := supportUnion X.supp C
  let m := StepOn.patternOf C
  unfold StepOn.weightWith
  by_cases hgood : Y.GoodOutput C V
  · rw [ite_eq_left hgood,ite_eq_left (hY.good_iff.mp hgood)]
    apply Finset.sum_congr rfl
    intro σ _
    apply integral_congr_ae
    filter_upwards [] with η
    apply integral_congr_ae
    filter_upwards [] with Z
    let A := Y.choice B m σ
    have hA : ∀ y k, A y = some k → k ∈ X.g.block :=
      IntegralBase.choice_mem Y C σ
    have hfirst := hX.integrand_eq A (Y.sample B m V η Z)
    change X.integrand B C V A (Y.sample B m V η Z) =
      X.integrand B C W A (Y.sample B m W η Z)
    rw [hfirst]
    have hctx : ReadContext X B C W (Y.sample B m V η Z) (Y.sample B m W η Z) :=
      ⟨hX.scales.grid,hX.coarse,hX.scales.side,Finset.Subset.rfl,hX.scales.avg,
        fun x hx => IntegralBase.sample_on_region Y hY.scales.grid hY.coarse B m W V hY.agree
          η Z x (sites_mono X (read_subset_support X hX.scales.grid hX.scales.side C) hx)⟩
    exact hctx.integrand_eq A hA hF hK hX.scales.threshold hX.scales.radius hX.scales.mask
  · rw [ite_eq_right hgood,ite_eq_right (mt hY.good_iff.mpr hgood)]

end SigmaModel.WeightLaw
