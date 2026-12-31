module

public import SigmaModel.Proofs.Exp.WeightLaw.MovingDifference
public import SigmaModel.Proofs.Exp.TransferBound.StepChart

/-! # Common moving marginal for two sampling laws (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates MeasureTheory Matrix Bg Filter DensityTransferBound
open scoped Matrix Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

open Classical in
/-- For the common physical test, the integrated difference of the density jets controls
the change in the two actual step marginal integrals. All geometric data and read sets
are shared. -/
theorem step_marginal_difference (r : ℕ) (X : StepOn 𝕜 n G G')
    (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
    (B : Finset G') (m : Finset (Mark G G')) (η : Config (X.fixed B m) n)
    (I₀ I : Finset G) (V : Config G' n) {j : ℕ} (A : Fin j → G' → Skew n)
    (hI₀ : I₀ ⊆ I) (hI : I ⊆ X.free B m) (hg : 0 < X.eps)
    (hsmall₀ : 0 ≤ 3*X.Kc*X.u) (hsmall : 3*X.Kc*X.u ≤ 1/8)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (Ψ : Config G' n → Config G n → 𝕜)
    (hdep : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B m : Finset G) : Set G))
    (hΨ : Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2))
    (hcap : ∀ V' q, Ψ V' q ≠ 0 → ∀ x ∈ I₀, X.turnSq V' q x ≤ (3*X.Kc*X.u)^2)
    (M Mbase : ℝ) (hM : 0 ≤ M) :
    let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
      X.T,X.T',X.F,X.K⟩
    let T := stepPoles X I V
    let S := heldSites I₀ I
    let R := stepFrames X I A
    let b := stepMean X B m η I V A
    let b' := stepMean Y B m η I V A
    let C := marginalCov X B m I hI
    let C' := marginalCov Y B m I hI
    (X.matC B m).PosSemidef → (Y.matC B m).PosSemidef →
    (C-γ • (1 : Matrix I I ℝ)).PosSemidef → (C'-γ • (1 : Matrix I I ℝ)).PosSemidef →
    ContDiffAt ℝ r b 0 → ContDiffAt ℝ r b' 0 →
    (∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0) →
    (∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ i ∈ S, ‖R z i (T i : Amb n)-T i‖ < 1/8) →
    (∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ v, LiftFlatScore.JetAt r
      (fun y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v)) z M) →
    (∀ v, jetNorm r (fun y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v))
      0 ≤ Mbase) →
    Integrable (fun v => jetNorm r (fun z =>
      movingWeight T S R b X.eps C v z - movingWeight T S R b' X.eps C' v z) 0)
      (volume.restrict (transportDomain T S)) →
    let f := fun z => (∫ Z, Ψ (rotateSpins A z V) (X.sample B m (rotateSpins A z V) η Z)
        ∂X.noise n B m) -
      (∫ Z, Ψ (rotateSpins A z V) (Y.sample B m (rotateSpins A z V) η Z) ∂Y.noise n B m)
    ContDiffAt ℝ r f 0 ∧ jetNorm r f 0 ≤
      gaussianScale (Fintype.card (AmbientIndex I n)) X.eps * Mbase *
        ∫ v in transportDomain T S, jetNorm r (fun z =>
          movingWeight T S R b X.eps C v z - movingWeight T S R b' X.eps C' v z) 0 := by
  intro Y T S R b b' C C' hXC hYC hC hC' hb hb' hR hNear hF hF₀ hL f
  have hPD (D : Matrix I I ℝ) (hD : (D-γ • 1).PosSemidef) : D.PosDef := by
    have h := (Matrix.PosDef.one (R := ℝ) (n := I)).smul hγ
    convert h.add_posSemidef hD using 1
    abel
  let Φ := stepTest X B m η I V A Ψ
  have hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n) := stepFrames_zero X I A
  obtain ⟨hs,hJ⟩ := moving_integral_difference r T S R b b' X.eps hg C C' γ hγ hγ₁
    (hPD C hC) (hPD C' hC') hC hC' hR₀ hR hb hb' hNear Φ
    (stepTest_measurable X B m η I V A Ψ hΨ)
    (stepTest_cap X B m η I₀ I V A Ψ hI₀ hcap hsmall₀ hsmall) M hM hF Mbase hF₀ hL
  have he : f = fun z =>
      (∫ Z, Φ z (movedSample T (R z) (b z) X.eps Z) ∂gaussianCoords 0 (componentwise n C)) -
      (∫ Z, Φ z (movedSample T (R z) (b' z) X.eps Z) ∂gaussianCoords 0 (componentwise n C')) := by
    funext z
    exact congrArg₂ (· - ·)
      (step_marginal_integral X B m η I V A hI hXC Ψ hΨ hdep z)
      (step_marginal_integral Y B m η I V A hI hYC Ψ hΨ hdep z)
  rw [he]
  exact ⟨hs,hJ⟩

end SigmaModel.WeightLaw
