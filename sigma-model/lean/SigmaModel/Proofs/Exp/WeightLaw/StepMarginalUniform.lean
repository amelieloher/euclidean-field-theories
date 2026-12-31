module

public import SigmaModel.Proofs.Exp.WeightLaw.GaussianScale
public import SigmaModel.Proofs.Exp.WeightLaw.StepMarginal
public import SigmaModel.Proofs.Exp.WeightLaw.MovingDensityUniform

/-! # Uniform continuity of step marginal integrals at fixed physical tests (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound Matrix MeasureTheory Bg Filter
open scoped Matrix Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

open Classical in
/-- Once the finite read set and upper and lower coefficient budgets are fixed, the step
marginal changes by at most a uniform multiple of the covariance and mean jet errors. -/
theorem step_marginal_uniform (r j : ℕ) (I : Finset G) (γ B₀ J H g₀ g₁ M : ℝ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B₀) (hJ : 0 ≤ J) (hH : 0 ≤ H)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G')
      (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
      (B : Finset G') (m : Finset (Mark G G')) (η : Config (X.fixed B m) n)
      (I₀ : Finset G) (V : Config G' n) (A : Fin j → G' → Skew n)
      (_hI₀ : I₀ ⊆ I) (hI : I ⊆ X.free B m) (t : ℝ)
      (Ψ : Config G' n → Config G n → 𝕜),
      let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O', S := S', poly := a'},
        X.T,X.T',X.F,X.K⟩
      let T := stepPoles X I V
      let S := heldSites I₀ I
      let R := stepFrames X I A
      let b := stepMean X B m η I V A
      let b' := stepMean Y B m η I V A
      let C := marginalCov X B m I hI
      let C' := marginalCov Y B m I hI
      g₀ ≤ X.eps → X.eps ≤ g₁ → 0 ≤ t →
      0 ≤ 3*X.Kc*X.u → 3*X.Kc*X.u ≤ 1/8 →
      (X.matC B m).PosSemidef → (Y.matC B m).PosSemidef →
      (C-γ • 1).PosSemidef → (C'-γ • 1).PosSemidef →
      (∀ i j, |C i j| ≤ B₀) → (∀ i j, |C' i j| ≤ B₀) →
      (∀ i j, |C i j-C' i j| ≤ t) →
      (∀ i, PointJet r (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        0 J) →
      (∀ i, PointJet r (fun z => b z i) 0 H) →
      (∀ i, PointJet r (fun z => b' z i) 0 H) →
      (∀ i, PointJet r (fun z => b z i-b' z i) 0 t) →
      (∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B m : Finset G) : Set G)) →
      Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2) →
      (∀ V' q, Ψ V' q ≠ 0 → ∀ x ∈ I₀, X.turnSq V' q x ≤ (3*X.Kc*X.u)^2) →
      (∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ i ∈ S, ‖R z i (T i : Amb n)-T i‖ < 1/8) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ v, PointJet r
        (fun y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v)) z D) →
      (∀ v, jetNorm r (fun y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v))
        0 ≤ M) →
      let f := fun z => (∫ Z, Ψ (rotateSpins A z V) (X.sample B m (rotateSpins A z V) η Z)
          ∂X.noise n B m) -
        (∫ Z, Ψ (rotateSpins A z V) (Y.sample B m (rotateSpins A z V) η Z) ∂Y.noise n B m)
      ContDiffAt ℝ r f 0 ∧ jetNorm r f 0 ≤ K*t := by
  obtain ⟨L,hL,h⟩ := moving_density_uniform (E := Fin j → ℝ) (ι := I) (n := n)
    r γ B₀ J H g₀ g₁ hγ hγ₁ hB hJ hH hg₀ hg₁
  let a := gaussianScale (Fintype.card (AmbientIndex I n)) g₀
  have ha : 0 < a := gaussianScale_pos _ hg₀
  let K := a*(M+1)*L
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro 𝕜 _ X O' S' a' B m η I₀ V A hI₀ hI t Ψ Y T S R b b' C C' hg0 hg1 ht hsmall₀ hsmall
    hXC hYC hC hC' hB1 hB2 hDiff hR hb hb' hbd hdep hΨ hcap hNear hF hF₀ f
  obtain ⟨D,hD,hF⟩ := hF
  have hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n) := stepFrames_zero X I A
  obtain ⟨hInt,hBound⟩ := h T S R b b' X.eps C C' t hg0 hg1 ht hC hC' hB1 hB2 hDiff
    hR₀ hR hb hb' hbd
  obtain ⟨hs,hJ'⟩ := step_marginal_difference r X O' S' a' B m η I₀ I V A hI₀ hI
    (hg₀.trans_le hg0) hsmall₀ hsmall γ hγ hγ₁ Ψ hdep hΨ hcap D M hD hXC hYC hC hC'
    (contDiffAt_pi.mpr fun i => (hb i).smooth) (contDiffAt_pi.mpr fun i => (hb' i).smooth)
    (fun i => (hR i).smooth) hNear hF hF₀ hInt
  refine ⟨hs,hJ'.trans ?_⟩
  have hscale := gaussianScale_antitone_fixed (Fintype.card (AmbientIndex I n)) hg₀ hg0
  have hscale' := gaussianScale_pos (Fintype.card (AmbientIndex I n)) (hg₀.trans_le hg0)
  calc
    _ ≤ gaussianScale (Fintype.card (AmbientIndex I n)) X.eps*M*(L*t) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ ≤ a*M*(L*t) := by gcongr
    _ ≤ K*t := by dsimp [K]; nlinarith [mul_nonneg (mul_nonneg ha.le hL.le) ht]

end SigmaModel.WeightLaw









