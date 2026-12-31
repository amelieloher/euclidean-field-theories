module

public import SigmaModel.Proofs.Exp.WeightLaw.TestPackage
public import SigmaModel.Proofs.Exp.WeightLaw.SelectionJets
public import SigmaModel.Proofs.Exp.IntegralBase.OuterLocal
public import SigmaModel.Proofs.Exp.Integrands.Fields
public import SigmaModel.Proofs.Exp.Invariant.Sample

/-! Fixed-spin integration and finite draw sums for the common law test (L7080–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical MeasureTheory IntegralBase Filter

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [NeZero n] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- A law integral with a bounded test is integrable in the fixed and free variables. -/
theorem bounded_inner (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (Ψ : Config G n → 𝕜) (hΨ : Measurable Ψ)
    (M : ℝ) (hM : ∀ q, ‖Ψ q‖ ≤ M) :
    Integrable (fun p : Config (X.fixed B m) n × (X.free B m × Fin n → ℝ) =>
      Ψ (X.sample B m V p.1 p.2)) ((productUnif (X.fixed B m) n).prod (X.noise n B m)) := by
  let : IsProbabilityMeasure (X.noise n B m) := ExpInvariant.probability_noise X B m
  have := isProbabilityMeasure_sphUnif (Nat.pos_of_ne_zero (NeZero.ne n))
  have : IsProbabilityMeasure (productUnif (X.fixed B m) n) := by
    unfold productUnif
    infer_instance
  have hm := hΨ.comp (IntegrandBounded.measurable_sample X B m V)
  exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => hM _)

omit [NeZero n] in
open Classical in
/-- Each inner integral is a measurable function of the fixed spins, even away from the tests. -/
theorem inner_measurable (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (Ψ : Config G n → 𝕜) (hΨ : Measurable Ψ) :
    Measurable (fun η => ∫ Z, Ψ (X.sample B m V η Z) ∂X.noise n B m) := by
  let : IsProbabilityMeasure (X.noise n B m) := ExpInvariant.probability_noise X B m
  have hm := hΨ.comp (IntegrandBounded.measurable_sample X B m V)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [NeZero n] [AddCommGroup G'] in
/-- Fixed-spin integration preserves the common difference jet. -/
theorem outer_difference_jet {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset G') (V : Config G' n)
    (u N : ℝ) (hu : 0 < u) (hN : 0 ≤ N) (Good : Config G' n → Prop)
    (f g : Ω → Config G' n → 𝕜)
    (hGood : ∀ j (A : Fin j → G' → Skew n), ∀ᶠ z in nhds 0, Good (rotateSpins A z V))
    (hJet : ∀ W, Good W → ∀ η, JetAt 8 u (fun P => f η P-g η P) W N)
    (hMeas : ∀ W, Good W → Measurable (fun η => f η W-g η W))
    (hLocal : ∀ η, DependsOn (fun W => f η W-g η W) (B : Set G'))
    (hInt : ∀ W, Good W → Integrable (fun η => f η W) μ ∧ Integrable (fun η => g η W) μ) :
    JetAt 8 u (fun W => (∫ η, f η W ∂μ)-(∫ η, g η W ∂μ)) V N := by
  have h := integral_jet_local μ u N hu hN B V (fun η W => f η W-g η W)
    Good hGood hJet hMeas hLocal
  have he (j : ℕ) (A : Fin j → G' → Skew n) :
      (fun z => ∫ η, f η (rotateSpins A z V)-g η (rotateSpins A z V) ∂μ) =ᶠ[nhds 0]
      fun z => (∫ η, f η (rotateSpins A z V) ∂μ)-(∫ η, g η (rotateSpins A z V) ∂μ) := by
    filter_upwards [hGood j A] with z hz
    exact integral_sub (hInt _ hz).1 (hInt _ hz).2
  refine ⟨fun j A => (h.1 j A).congr_of_eventuallyEq (he j A).symm,fun j hj A hA => ?_⟩
  rw [← ((he j A).iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.2 j hj A hA

end SigmaModel.WeightLaw
