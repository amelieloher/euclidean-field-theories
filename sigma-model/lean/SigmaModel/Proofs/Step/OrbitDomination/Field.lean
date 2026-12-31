module

public import SigmaModel.Proofs.Step.OrbitDomination.Sample
public import SigmaModel.Proofs.Step.OrbitDomination.AffineDomination

/-! Smooth affine Gaussian field for MovedIntegrandDomination (L1818–L1823). -/

public section

namespace SigmaModel.OrbitDomination

open GaussianCoordinates MeasureTheory
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (x : G) (Q : Finset G)

private noncomputable def siteCoord (y : angleSites X x Q) :
    (X.free (X.regionOf x Q) ∅ × Fin n → ℝ) →L[ℝ] Amb n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (⟨y, angleSites_free X x Q y⟩, i))

private noncomputable def affineField {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (V : P → Config G' n) (z : P) :
    (ℝ × (X.free (X.regionOf x Q) ∅ × Fin n → ℝ)) →L[ℝ]
      P × (angleSites X x Q → Amb n) :=
  let B := X.regionOf x Q
  let T := fun y : angleSites X x Q => X.parent (V z) y
  let μ := fun y : angleSites X x Q => X.mu
    ⟨B, ∅, V z, X.withFixed B ∅ (V z) (fun y => X.parent (V z) y)⟩ y
  ((ContinuousLinearMap.fst ℝ ℝ _).smulRight z).prod
    (ContinuousLinearMap.pi fun y =>
      (ContinuousLinearMap.fst ℝ ℝ _).smulRight (μ y) +
        X.eps • ((tangL (T y : Amb n)).comp
          ((siteCoord X x Q y).comp (ContinuousLinearMap.snd ℝ ℝ _))))

private theorem affineField_second {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (V : P → Config G' n) (z : P)
    (p : ℝ × (X.free (X.regionOf x Q) ∅ × Fin n → ℝ)) (y : angleSites X x Q) :
    (affineField X x Q V z p).2 y =
      p.1 • X.mu ⟨X.regionOf x Q, ∅, V z,
        X.withFixed (X.regionOf x Q) ∅ (V z) (fun y => X.parent (V z) y)⟩ y +
      X.eps • tang (X.parent (V z) y : Amb n)
        (WithLp.toLp 2 fun i => p.2 (⟨y, angleSites_free X x Q y⟩, i)) := by
  rfl

private theorem affineField_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (V : P → Config G' n) (z : P) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
    affineField X x Q V z (1, Z) = (z, movedCoord X x Q (V z) Z) := by
  apply Prod.ext
  · change (1 : ℝ) • z = z
    exact one_smul _ _
  · funext y
    rw [affineField_second]
    simp only [movedCoord, tangentSample, one_smul]

private theorem affineField_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : ℕ} {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hco : X.T.IsCoarse X.g X.T')
    (V : P → Config G' n) (hV : ∀ y, ContDiff ℝ r (fun z => (V z y : Amb n))) :
    ContDiff ℝ r (affineField X x Q V) := by
  classical
  rw [contDiff_clm_apply_iff]
  intro p
  have h₁ : ContDiff ℝ r (fun z => (affineField X x Q V z p).1) :=
    contDiff_id.const_smul _
  have h₂ : ContDiff ℝ r (fun z => (affineField X x Q V z p).2) := by
    apply contDiff_pi.mpr
    intro y
    simp only [affineField_second]
    have hμ : ContDiff ℝ r (fun z => X.mu ⟨X.regionOf x Q, ∅, V z,
        X.withFixed (X.regionOf x Q) ∅ (V z) (fun y => X.parent (V z) y)⟩ y) := by
      have hempty (z : P) : X.withFixed (X.regionOf x Q) ∅ (V z)
          (fun y => X.parent (V z) y) = X.withFixed (X.regionOf x Q) ∅ (V z)
          (fun i : X.fixed (X.regionOf x Q) ∅ => X.parent (V 0) i) := by
        funext a
        simp [StepOn.withFixed, StepOn.fixed, near_empty X]
      simp only [hempty]
      exact TransferSmooth.mu_smooth X hg hco _ _
        (fun i => X.parent (V 0) i) V hV ⟨y, angleSites_free X x Q y⟩
    have hT : ContDiff ℝ r (fun z => (X.parent (V z) y : Amb n)) := hV _
    have ht : ContDiff ℝ r (fun z => tang (X.parent (V z) y : Amb n)
        (WithLp.toLp 2 fun i => p.2 (⟨y, angleSites_free X x Q y⟩, i))) := by
      unfold tang
      exact contDiff_const.sub ((hT.inner ℝ contDiff_const).smul hT)
    exact (hμ.const_smul _).add (ht.const_smul _)
  exact h₁.prodMk h₂

/-- A single-step version of the target, requiring only grid regularity and the small cutoff. -/
theorem moved_domination {r : ℕ} {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hco : X.T.IsCoarse X.g X.T') (hu : 0 < X.u) (hK : 0 < X.Kc * X.u)
    (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (E : Finset (EdgeOf G)) (f : Config G n → 𝕜) (N : ℝ)
    (hf : X.T.IsTermAt r X.u x Q E f N) (V : Config G' n)
    (m : ℕ) (A : Fin m → G' → Skew n) :
    let μ := X.noise n (X.regionOf x Q) ∅
    let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
    ∃ ε : ℝ, 0 < ε ∧ ∃ N', Integrable N' μ ∧
      (∀ z : Fin m → ℝ, ‖z‖ < ε → ∀ j ≤ r,
        AEStronglyMeasurable (fun Z => iteratedFDeriv ℝ j (fun t => W t Z) z) μ) ∧
      (∀ᵐ Z ∂μ, ContDiffOn ℝ r (fun t => W t Z) (Metric.ball 0 ε) ∧
        ∀ z : Fin m → ℝ, ‖z‖ < ε → ∀ j ≤ r,
          ‖iteratedFDeriv ℝ j (fun t => W t Z) z‖ ≤ N' Z) := by
  classical
  let V' := fun z => rotateSpins A z V
  have hV : ∀ y, ContDiff ℝ r (fun z => (V' z y : Amb n)) := by
    intro y
    simp_rw [V', ObsJets.rotateSpins_ambient]
    exact ((TransferSmooth.rotationParam_smooth A y).of_le (by simp)).clm_apply contDiff_const
  have h := affine_domination r (chartIntegrand X x Q V' E f)
    (chartIntegrand_smooth X x Q V' hV E f N hf hu)
    (chartIntegrand_zero X x Q V' E f)
    (affineField X x Q V') (affineField_smooth X x Q hg hco V' hV)
    (fun z Z => congrArg Prod.fst (affineField_apply X x Q V' z Z))
    (X.noise n (X.regionOf x Q) ∅) (fun k =>
      Bg.Homotopy.gaussian_power_integrable _ _ k)
  have he (z : Fin m → ℝ) (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
      chartIntegrand X x Q V' E f (affineField X x Q V' z (1, Z)) =
        X.movedIntegrand x Q E f (rotateSpins A z V) Z := by
    rw [affineField_apply]
    exact chartIntegrand_eq X x Q V' E f hf.supp.2.1 hf.isLocal hK hcap z Z
  simpa only [he] using h

end SigmaModel.OrbitDomination
