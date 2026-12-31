module

public import SigmaModel.Proofs.Lift.InverseSource.CommonGaussian
public import SigmaModel.Proofs.Lift.VectorPatch.Frame
public import SigmaModel.Proofs.Lift.Gaussian.Covariance
public import SigmaModel.Proofs.Lift.UncutEquivariance.Source
public import SigmaModel.Proofs.Lift.UncutEquivariance.Action

/-! L3917, L3950 and L4036. The scalar inverse in the common frame is the
orthogonal transport of the parent-frame inverse. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L]

@[expose] def commonSource (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords) : ℝ :=
  let V := D.chart.outputAt e p.1
  D.uncutSource V α (D.chart.commonFrame e V *ᵥ p.2) - D.uncutSource V α 0

@[expose] def commonPerturbation (D : LiftStepData n L) (e : Sph n)
    (p : D.CommonCoords) : ℝ :=
  let V := D.chart.outputAt e p.1
  D.chart.perturbation V (D.chart.commonFrame e V *ᵥ p.2)

/-- Qualitative polynomial jets in each parent-frame slice. -/
theorem parent_slice_jets (D : LiftStepData n L) (hn : 3 ≤ n)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ}
    (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hb : 1 ≤ D.strength) (hs : 2 ≤ Real.log D.strength)
    (hg : 0 ≤ spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) :
    HasPolynomialJets (D.chart.perturbation V) ∧
      HasPolynomialJets (fun z => D.uncutSource V α z - D.uncutSource V α 0) := by
  obtain ⟨f, hf, htrace⟩ := LiftUncut.joint_extension D hn hl.2.1 hl.2.2.1
    hl.2.2.2.2.1 hl.2.2.2.2.2.2.1 (by linarith) hb
  refine ⟨LiftUncut.perturbation_jets D.chart V hg (by change 1 ≤ Real.log D.strength; linarith)
    hsmall f hf htrace, ?_⟩
  exact LiftUncut.source_jets D V (Pi.single α 1) hg (by linarith) hsmall f hf htrace

/-- Transport the exact inverse from the parent-frame data to the joint chart. -/
theorem inverse_in_common_frame (D : LiftStepData n L) (e : Sph n) {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C)
    (hprec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords)
    (hp : p.1 ∈ outputDomain D.chart e)
    (hW : HasPolynomialJets (D.chart.perturbation (D.chart.outputAt e p.1)))
    (hf : HasPolynomialJets (fun z => D.uncutSource (D.chart.outputAt e p.1) α z -
      D.uncutSource (D.chart.outputAt e p.1) α 0)) (J : ℕ) :
    let V := D.chart.outputAt e p.1
    let R := D.chart.commonFrame e V
    let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
    let m := liftGaussianMean P (D.chart.drift V)
    let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
    Rᵀ *ᵥ liftInverseScalar P m (D.chart.perturbation V) f J (R *ᵥ p.2) =
      liftInverseScalar (commonCovariance D e C p.1) (commonMean D e C p.1)
        (fun z => commonPerturbation D e (p.1, z))
        (fun z => commonSource D e α (p.1, z)) J p.2 := by
  classical
  intro V R P m f
  have hR := commonFrame_orthogonal D.chart e V
    (fun x => lt_of_lt_of_le (by norm_num) (output_inner_nonneg D.chart e hp _))
  have hR₁ : Rᵀ * R = 1 := by
    ext i j
    have hh := congr_fun (congr_fun hR.1 i) j
    by_cases hij : i = j <;> simpa [Matrix.one_apply, R, hij] using hh
  have hR₂ : R * Rᵀ = 1 := by
    ext i j
    have hh := congr_fun (congr_fun hR.2 i) j
    by_cases hij : i = j <;> simpa [Matrix.one_apply, R, hij] using hh
  have hpos : P.PosDef :=
    (LiftGaussian.proof c C hc hcC (D.chart.precision V) (Real.log D.strength) (hprec V)).1
  have h := (LiftInverseFrame.proof P Rᵀ m (D.chart.perturbation V) f (fun _ _ => 0)
    hpos (by simpa only [Matrix.transpose_transpose] using hR₁)
    (by simpa only [Matrix.transpose_transpose] using hR₂) hW hf
    (fun _ => Bg.Homotopy.jets_const 0) J (R *ᵥ p.2)).1
  have hcov : commonCovariance D e C p.1 = Rᵀ * P * R :=
    covariance_conjugate _ _ _ R hR₁ hR₂
  have hmean : commonMean D e C p.1 = Rᵀ *ᵥ m := by
    unfold commonMean liftGaussianMean
    rw [hcov]
    change -((Rᵀ * P * R) *ᵥ (Rᵀ *ᵥ D.chart.drift V)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hR₂, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    change _ = Rᵀ *ᵥ -(P *ᵥ D.chart.drift V)
    rw [Matrix.mulVec_neg]
  rw [hcov, hmean]
  change _ = liftInverseScalar (Rᵀ * P * R) (Rᵀ *ᵥ m)
    (D.chart.perturbation V ∘ fun z => R *ᵥ z) (f ∘ fun z => R *ᵥ z) J p.2
  simpa only [Matrix.transpose_transpose, Matrix.mulVec_mulVec, hR₁, Matrix.one_mulVec]
    using h.symm

end

end SigmaModel.LiftInverseSource

