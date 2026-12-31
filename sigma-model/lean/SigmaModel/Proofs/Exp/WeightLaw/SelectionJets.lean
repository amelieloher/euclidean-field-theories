module

public import SigmaModel.Proofs.Exp.WeightLaw.CommonWeight
public import SigmaModel.Proofs.Exp.IntegralBase.SumJets

/-! # Combining the draw-wise mixed-law jets at the common output (L7087–L7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical MeasureTheory Filter

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The draw sum preserves the bound on the difference of the two integrated law jets. -/
theorem selection_jet_difference (r : ℕ) (X : StepData) (O' : StepOps Lattice Lattice)
    (S' : StepGeometry) (a' : PolyCoef)
    (T : Periods G) (T' : Periods G') (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G)
    (C : Finset (StepLabel G G')) (V : Config G' n) (K : ℝ) :
    let Y : StepOn 𝕜 n G G' := ⟨X,T,T',F,Kf⟩
    let Y' : StepOn 𝕜 n G G' := ⟨{X with O := O', S := S', poly := a'},T,T',F,Kf⟩
    let B := Bg.Polymer.supportUnion Y.supp C
    let m := StepOn.patternOf C
    let f := fun (σ : Y.drawn B m → Option Y.g.block) (W : Config G' n) =>
      (∫ η, ∫ Z, Y.integrand B C W (Y.choice B m σ) (Y.sample B m W η Z)
        ∂Y.noise n B m ∂productUnif (Y.fixed B m) n) -
      (∫ η, ∫ Z, Y.integrand B C W (Y.choice B m σ) (Y'.sample B m W η Z)
        ∂Y'.noise n B m ∂productUnif (Y.fixed B m) n)
    (∀ j (A : Fin j → G' → Skew n), ∀ᶠ z in nhds 0, Y.GoodOutput C (rotateSpins A z V)) →
    (∀ σ, JetAt r Y.u' (f σ) V K) →
    JetAt r Y.u' (fun W => Y.selections.weight C W-Y.weightWith Y' C W) V
      (Fintype.card (Y.drawn B m → Option Y.g.block)*K) := by
  intro Y Y' B m f hGood hDraw
  let choices := Y.drawn B m → Option Y.g.block
  have hsum := IntegralBase.jetAt_sum Y.u' V (Finset.univ : Finset choices) f K
    (fun σ _ => hDraw σ)
  have heq (j : ℕ) (A : Fin j → G' → Skew n) :
      (fun z => Y.selections.weight C (rotateSpins A z V) -
        Y.weightWith Y' C (rotateSpins A z V)) =ᶠ[nhds 0]
      fun z => ∑ σ : choices, f σ (rotateSpins A z V) := by
    filter_upwards [hGood j A] with z hz
    let W := rotateSpins A z V
    have he := common_weightWith X O' S' a' T T' F Kf C W
    change Y.weightWith Y' C W = _ at he
    change Y.weightIn B C W-Y.weightWith Y' C W = _
    rw [he]
    unfold StepOn.weightIn
    rw [ite_eq_left hz,ite_eq_left hz]
    exact (Finset.sum_sub_distrib _ _).symm
  refine ⟨fun j A => (hsum.1 j A).congr_of_eventuallyEq (heq j A),fun j hj A hA => ?_⟩
  rw [((heq j A).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hsum.2 j hj A hA

end SigmaModel.WeightLaw


