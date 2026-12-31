module

public import SigmaModel.Proofs.Lift.InverseSource.AngleSetup

/-! L3917 and L4036. Transport the coordinatewise error jets through
the common frame using equality of germs on the output chart. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg Filter Set
open scoped Matrix Topology

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- The parent-frame inverse error and common-frame inverse error have
identical jets on the coherent box. -/
theorem transport_error (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) {c C A : ℝ} {d : ℕ}
    (hc : 0 < c) (hcC : c ≤ C) (hdata : CommonGaussianBudget D e c C A d)
    (hjets : ∀ V, HasPolynomialJets (D.chart.perturbation V) ∧
      HasPolynomialJets (fun z => D.uncutSource V α z - D.uncutSource V α 0))
    (J : ℕ) (q₀ q₁ : D.InputCoord → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (K : ℝ) (i : D.InputCoord)
    (h : LiftJetLe 2 (D.commonBox 55) K (fun p =>
      liftInverseScalar (commonCovariance D e C p.1) (commonMean D e C p.1)
        (fun z => commonPerturbation D e (p.1,z)) (fun z => commonSource D e α (p.1,z))
        J p.2 i - D.evalCommon (q₀ i) p - spinNoise D.strength * D.evalCommon (q₁ i) p)) :
    LiftJetLe 2 (D.commonBox 55) K (fun p =>
      let V := D.chart.outputAt e p.1
      let R := D.chart.commonFrame e V
      let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
      let m := liftGaussianMean P (D.chart.drift V)
      let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
      (Rᵀ *ᵥ liftInverseScalar P m (D.chart.perturbation V) f J (R *ᵥ p.2)) i -
        D.evalCommon (q₀ i) p - spinNoise D.strength * D.evalCommon (q₁ i) p) := by
  let f := fun p : D.CommonCoords =>
    let V := D.chart.outputAt e p.1
    let R := D.chart.commonFrame e V
    let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
    let m := liftGaussianMean P (D.chart.drift V)
    let a := fun y => D.uncutSource V α y - D.uncutSource V α 0
    (Rᵀ *ᵥ liftInverseScalar P m (D.chart.perturbation V) a J (R *ᵥ p.2)) i -
      D.evalCommon (q₀ i) p - spinNoise D.strength * D.evalCommon (q₁ i) p
  let f' := fun p : D.CommonCoords =>
    liftInverseScalar (commonCovariance D e C p.1) (commonMean D e C p.1)
      (fun z => commonPerturbation D e (p.1,z)) (fun z => commonSource D e α (p.1,z))
      J p.2 i - D.evalCommon (q₀ i) p - spinNoise D.strength * D.evalCommon (q₁ i) p
  have he (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) : f =ᶠ[𝓝 p] f' := by
    have hp' : p.1 ∈ outputDomain D.chart e :=
      outputDomain_of_norm D.chart e (hp.1.trans (by linarith)) hdata.small
    filter_upwards [((outputDomain_open D.chart e).preimage continuous_fst).mem_nhds hp']
      with y hy
    have hh := hjets (D.chart.outputAt e y.1)
    dsimp only [f, f']
    rw [inverse_in_common_frame D e hc hcC hdata.precise α y hy hh.1 hh.2 J]
  change LiftJetLe 2 (D.commonBox 55) K f
  change LiftJetLe 2 (D.commonBox 55) K f' at h
  refine ⟨h.1.congr fun p hp => (he p hp).eq_of_nhds, fun j hj p hp => ?_⟩
  rw [((he p hp).iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.2 j hj p hp

end

end SigmaModel.LiftInverseSource
