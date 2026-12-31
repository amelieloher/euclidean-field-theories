module

public import SigmaModel.Proofs.Exp.WeightLaw.MovingLogJets
public import SigmaModel.Proofs.Exp.WeightLaw.JointLog
public import SigmaModel.Proofs.Exp.WeightLaw.DensityJetIntegral
public import SigmaModel.Proofs.Exp.WeightLaw.DensityJetMeas

/-! # Uniform integrated continuity of the moving Gaussian density (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound MeasureTheory Matrix Bg
open scoped Matrix
local notation "PointJet" => LiftFlatScore.JetAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem moving_log_joint_from_bounds (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n)
    (g : ℝ) (C : Matrix ι ι ℝ) (γ J B M : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hJ : 0 ≤ J) (hB : 1 ≤ B) (hC : (C-γ • 1).PosSemidef)
    (hCB : ∀ i j, |C i j| ≤ B)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, PointJet r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 J)
    (hm : ∀ i, PointJet r (fun z => m z i) 0 M)
    (v : ι → Amb n) (hv : v ∈ transportDomain T S) :
    ContDiffAt ℝ r (fun p : E × (ι → Amb n) =>
      movingExponent T S (R p.1) (m p.1) g C p.2 + chartLogWeight T S R p.2 p.1) (0,v) := by
  let G := fun z => extendedCov T (R z) C
  let A := (2 ^ (6*r)*J^2+2)*B*(1+Fintype.card (AmbientIndex ι n) : ℝ)^4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hj (i j : AmbientIndex ι n) : PointJet r (fun z => G z i j) 0 A :=
    augmentedCovariance_jet r T
      (fun z k => (R z k).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      C 0 J B hJ hB hCB hR i j
  obtain ⟨D,p,hD,hd⟩ := JetNormMatrixLogDet.proof r
  obtain ⟨hi,hl⟩ := hd G 0 γ ((r+1:ℝ)*A) hγ (by positivity)
    (extendedCov_lower T (R 0) C γ hγ₁ hC)
    (fun i j => ⟨(hj i j).smooth,factorial_jet_le (hj i j)⟩)
  have hm' : ContDiffAt ℝ r m 0 := contDiffAt_pi.mpr fun i => (hm i).smooth
  exact moving_log_joint_smooth r T S R m g C hR₀ (fun i => (hR i).smooth) hm'
    hl.1 (fun i j => (hi i j).1) v hv

/-- The L¹ norm of the density-jet difference at the common chart is controlled uniformly
by the differences of the finite covariance and mean jets. The law may vary throughout a
compact interval of positive Gaussian scales. -/
theorem moving_density_uniform (r : ℕ) (γ B J M g₀ g₁ : ℝ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    ∃ L : ℝ, 0 < L ∧ ∀ (T : ι → Sph n) (S : Finset ι)
      (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : E → ι → Amb n)
      (g : ℝ) (C C' : Matrix ι ι ℝ) (t : ℝ),
      g₀ ≤ g → g ≤ g₁ → 0 ≤ t →
      (C-γ • 1).PosSemidef → (C'-γ • 1).PosSemidef →
      (∀ i j, |C i j| ≤ B) → (∀ i j, |C' i j| ≤ B) →
      (∀ i j, |C i j-C' i j| ≤ t) →
      (∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n)) →
      (∀ i, PointJet r
        (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 J) →
      (∀ i, PointJet r (fun z => m z i) 0 M) →
      (∀ i, PointJet r (fun z => m' z i) 0 M) →
      (∀ i, PointJet r (fun z => m z i-m' z i) 0 t) →
      Integrable (fun v => jetNorm r (fun z =>
        movingWeight T S R m g C v z-movingWeight T S R m' g C' v z) 0)
          (volume.restrict (transportDomain T S)) ∧
      (∫ v in transportDomain T S, jetNorm r (fun z =>
        movingWeight T S R m g C v z-movingWeight T S R m' g C' v z) 0) ≤ L*t := by
  obtain ⟨K,a,hK,ha,hLog⟩ := moving_log_jets (E := E) (ι := ι) (n := n)
    r γ B J M g₀ g₁ hγ hγ₁ hB hJ hM hg₀ hg₁
  obtain ⟨L,hL,hInt⟩ := moving_density_jet_integral (E := E) (ι := ι) (n := n) r K a hK.le ha
  refine ⟨L,hL,?_⟩
  intro T S R m m' g C C' t hg0 hg1 ht hC hC' hB1 hB2 hDiff hR₀ hR hm hm' hmd
  have hR' := fun i => (hR i).smooth.continuousAt
  apply hInt T S R m m' g C C' 0 t ht hR₀ hR'
  · exact hLog T S R m m' g C C' 0 t hg0 hg1 ht hC hC' hB1 hB2 hDiff hR₀ hR hm hm' hmd
  · exact moving_density_jet_measurable r T S R m m' g C C' 0 hR₀ hR'
      (moving_log_joint_from_bounds r T S R m g C γ J B M hγ hγ₁ hJ hB hC hB1 hR₀ hR hm)
      (moving_log_joint_from_bounds r T S R m' g C' γ J B M hγ hγ₁ hJ hB hC' hB2 hR₀ hR hm')

end SigmaModel.WeightLaw


