module

public import SigmaModel.Proofs.Exp.WeightLaw.InnerTests
public import SigmaModel.Proofs.Exp.WeightLaw.ReadMeas

/-! One draw averaged over the fixed spins (L7087–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase MeasureTheory Filter

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The inner integral, with the physical test of X and the law of Z. -/
@[expose] noncomputable def lawRead (X Z : StepOn 𝕜 n G G') (B : Finset G')
    (C : Finset (StepLabel G G')) (A : G' → Option Lattice)
    (η : Config (Z.fixed B (StepOn.patternOf C)) n) (V : Config G' n) : 𝕜 :=
  ∫ z, X.integrand B C V A (Z.sample B (StepOn.patternOf C) V η z)
    ∂Z.noise n B (StepOn.patternOf C)

/-- Measurability of the common test under either law. -/
theorem lawRead_measurable (X Z : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (M : ℝ) (hTest : TestPackage X C M) (B : Finset G') (hB : X.selections.support C = B)
    (A : G' → Option Lattice) (V : Config G' n) :
    Measurable (fun η => lawRead X Z B C A η V) := by
  have hm := test_measurable_at X C M hTest B hB A V
  unfold lawRead
  exact inner_measurable Z B (StepOn.patternOf C) V (X.integrand B C V A) hm

/-- Absolute integrability of the outer fixed-spin integral. -/
theorem lawRead_integrable [NeZero n] (X Z : StepOn 𝕜 n G G') (C : Finset (StepLabel G G'))
    (M : ℝ) (hTest : TestPackage X C M) (B : Finset G') (hB : X.selections.support C = B)
    (A : G' → Option Lattice) (hA : ∀ y k, A y = some k → k ∈ X.g.block)
    (V : Config G' n) (hV : X.GoodOutput C V) :
    Integrable (fun η => lawRead X Z B C A η V)
      (productUnif (Z.fixed B (StepOn.patternOf C)) n) := by
  have hm := test_measurable_at X C M hTest B hB A V
  unfold lawRead
  have hv : ∀ q, ‖X.integrand B C V A q‖ ≤ M := by
    rw [← hB]
    exact hTest.value A hA V hV
  let : IsProbabilityMeasure (Z.noise n B (StepOn.patternOf C)) :=
    ExpInvariant.probability_noise Z B (StepOn.patternOf C)
  exact (bounded_inner Z B (StepOn.patternOf C) V (X.integrand B C V A) hm M hv).integral_prod_left

/-- Integrating the inner difference jet over the fixed configuration. -/
theorem lawRead_outer_jet [NeZero n] (X : StepOn 𝕜 n G G')
    (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
    (C : Finset (StepLabel G G')) (M N : ℝ) (hTest : TestPackage X C M)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hu : 0 < X.u') (hN : 0 ≤ N)
    (A : G' → Option Lattice) (hA : ∀ y k, A y = some k → k ∈ X.g.block)
    (V : Config G' n) (hV : X.GoodOutput C V) :
    let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
      X.T,X.T',X.F,X.K⟩
    let B := X.selections.support C
    let m := StepOn.patternOf C
    (∀ W, X.GoodOutput C W → ∀ η,
      JetAt 8 X.u' (fun P => lawRead X X B C A η P-lawRead X Y B C A η P) W N) →
    JetAt 7 X.u' (fun W =>
      (∫ η, lawRead X X B C A η W ∂productUnif (X.fixed B m) n)-
      (∫ η, lawRead X Y B C A η W ∂productUnif (X.fixed B m) n)) V N := by
  intro Y B m hJet
  have : IsProbabilityMeasure (sphUnif n) :=
    isProbabilityMeasure_sphUnif (Nat.pos_of_ne_zero (NeZero.ne n))
  have : IsProbabilityMeasure (productUnif (X.fixed B m) n) := by
    unfold productUnif
    infer_instance
  have h := outer_difference_jet (productUnif (X.fixed B m) n) B V X.u' N hu hN
    (X.GoodOutput C) (lawRead X X B C A) (lawRead X Y B C A)
    (good_germ X C V hV) hJet
    (fun W _ => (lawRead_measurable X X C M hTest B rfl A W).sub
      (lawRead_measurable X Y C M hTest B rfl A W))
    (inner_output_local X O' S' a' C M hTest hg hc B rfl A hA)
    (fun W hW => ⟨lawRead_integrable X X C M hTest B rfl A hA W hW,
      lawRead_integrable X Y C M hTest B rfl A hA W hW⟩)
  exact ⟨fun j D => (h.1 j D).of_le (by norm_num),fun j hj D hD => h.2 j (by omega) D hD⟩

end SigmaModel.WeightLaw



