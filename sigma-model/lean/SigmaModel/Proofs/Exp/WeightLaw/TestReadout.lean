module

public import SigmaModel.Proofs.Exp.WeightLaw.TestBounds
public import SigmaModel.Proofs.Exp.TransferBound.StepChart
public import SigmaModel.Proofs.Exp.TransferBound.TestOrbit
public import SigmaModel.Proofs.Tools.Jet.Conversions

/-! # Common-chart test readout and bounds for the nearby-law integral (L7087–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound IntegralBase MeasureTheory Filter Bg Classical
open scoped Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The common test in reference coordinates inherits the bound of the physical
moving test, while the local domination bound may depend on the rotation family. -/
theorem test_chart_jets (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G'))
    (I₀ I : Finset G) (V : Config G' n) (η : Config (X.fixed B m) n)
    {j : ℕ} (A : Fin j → G' → Skew n) (hI : I ⊆ X.free B m) (hu : 0 < X.u')
    (Ψ : Config G' n → Config G n → 𝕜) (Good : Config G' n → Prop) (M : ℝ) (hM : 0 ≤ M)
    (hGood : Good V) (hGood' : ∀ᶠ z in nhds (0 : Fin j → ℝ), Good (rotateSpins A z V))
    (hdepV : ∀ q, DependsOn (fun V' => Ψ V' q) (B : Set G'))
    (hdepq : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B m : Finset G) : Set G))
    (hs : ∀ V', Good V' → ∀ q k (D : Fin k → G' → Skew n),
      ContDiffAt ℝ 8 (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B m) D z q)) 0)
    (hb : ∀ V', Good V' → ∀ q k (D : Fin k → G' → Skew n), k ≤ 8 →
      (∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) →
      ∀ l ≤ 8, ‖iteratedFDeriv ℝ l (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B m) D z q)) 0‖ ≤ M) :
    let T := stepPoles X I V
    let S := heldSites I₀ I
    let R := stepFrames X I A
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ v, PointJet 8
      (fun y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v)) z D) ∧
    (j ≤ 8 → (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) → ∀ v, jetNorm 8
        (fun y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v)) 0 ≤ Real.exp 1*M) := by
  intro T S R
  let q := fun v : I → Amb n => restrictedInput X B m I V η (fun i => chartSpin (T i) (v i))
  have he (v : I → Amb n) : (fun y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v)) =
      fun y => Ψ (rotateSpins A y V) (X.moveInput (I₀ ∪ X.fixed B m) A y (q v)) := by
    funext y
    exact stepTest_held X B m η I₀ I V A Ψ hI hdepq y v
  have hmix (V' : Config G' n) (hV : Good V') (q : Config G n) (k : ℕ) (hk : k ≤ 8)
      (D : Fin k → G' → Skew n)
      (hD : ∀ i y v, ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖) :
      ‖iteratedFDeriv ℝ k (fun z => Ψ (rotateSpins D z V')
        (X.moveInput (I₀ ∪ X.fixed B m) D z q)) 0 fun i => Pi.single i 1‖ ≤ M := by
    let f := fun z => Ψ (rotateSpins D z V') (X.moveInput (I₀ ∪ X.fixed B m) D z q)
    have h := (iteratedFDeriv ℝ k f 0).le_opNorm (fun i => Pi.single i (1:ℝ))
    have h' : ‖iteratedFDeriv ℝ k f 0 (fun i => Pi.single i 1)‖ ≤
        ‖iteratedFDeriv ℝ k f 0‖ := by simpa [Pi.norm_single] using h
    exact h'.trans (hb V' hV q k D hk hD k hk)
  obtain ⟨D,hD,hDom⟩ := local_test_jets X B m I₀ I Ψ V Good 8 j A hu hGood'
    hdepV hdepq hs M hM hmix
  constructor
  · refine ⟨D,zero_le_one.trans hD,?_⟩
    filter_upwards [hDom] with z hz v
    rw [he]
    exact hz (q v)
  · intro hj hA v
    rw [he]
    exact Tools.jetAt_jetNorm_le ⟨hs V hGood (q v) j A,
      fun k hk => hb V hGood (q v) j A hj hA k hk⟩

end SigmaModel.WeightLaw
