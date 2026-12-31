module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Exp.MarkedJet.Smooth

/-! Unmarked selection integrals for LowWindowRetainedBound, L2012–L2026. -/

public section

namespace SigmaModel.WindowRetained

open MeasureTheory

/-- With no marks, the compulsory factor and the fixed-spin and draw integrations disappear. -/
theorem weight_unmarked {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (B : Finset G') (C : Finset (StepLabel G G')) (V : Config G' n)
    (hn : 0 < n) (hmarks : StepOn.patternOf C = ∅) (hgood : X.GoodOutput C V) :
    X.weightIn B C V =
      ∫ Z, ∏ l ∈ C, X.factor (X.calmState B V Z) l ∂X.noise n B ∅ := by
  classical
  have hnear (t : ℝ) (a : Lattice) : ¬ X.Near ∅ t a := by
    simp [StepOn.Near, IsNear]
  have hd : X.drawn B ∅ = ∅ := by simp [StepOn.drawn, hnear]
  have hf : X.fixed B ∅ = ∅ := by simp [StepOn.fixed, hnear]
  let : IsEmpty (X.drawn B ∅) := by rw [hd]; infer_instance
  let : IsEmpty (X.fixed B ∅) := by rw [hf]; infer_instance
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X.fixed B ∅) n) := by
    unfold productUnif
    infer_instance
  unfold StepOn.weightIn
  rw [ite_eq_left hgood, hmarks]
  have hi (A : G' → Option Lattice) (q : Config G n) :
      X.integrand B C V A q = ∏ l ∈ C, X.factor ⟨B, ∅, V, q⟩ l := by
    unfold StepOn.integrand
    simp only [hmarks]
    rw [MarkedJets.marked_empty X _ _ _ rfl]
    simp
  simp only [hi]
  have he : (fun η : Config (X.fixed B ∅) n =>
      ∫ Z, ∏ l ∈ C, X.factor ⟨B, ∅, V, X.sample B ∅ V η Z⟩ l ∂X.noise n B ∅) =
      fun _ => ∫ Z, ∏ l ∈ C, X.factor (X.calmState B V Z) l ∂X.noise n B ∅ := by
    funext η
    have hη : η = fun y : X.fixed B ∅ => X.parent V y := funext fun y => isEmptyElim y
    rw [hη]
    rfl
  simp only [he, integral_const, probReal_univ, one_smul]
  have : Unique (X.drawn B ∅ → Option X.g.block) := inferInstance
  simp

end SigmaModel.WindowRetained
