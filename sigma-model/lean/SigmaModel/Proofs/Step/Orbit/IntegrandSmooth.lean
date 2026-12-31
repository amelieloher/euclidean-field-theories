module

public import SigmaModel.Proofs.Step.OrbitDomination.Sample

/-! Smoothness at each fixed noise, including zero (L1820–L1823, L1842–L1847).
The compact chart representative is used to handle the cutoffs. -/

public section

namespace SigmaModel.Orbit

open OrbitDomination GaussianCoordinates

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (x : G) (Q : Finset G)

private theorem movedCoord_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {r : ℕ} {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (V : D → Config G' n) (hV : ∀ Y, ContDiff ℝ r (fun z => (V z Y : Amb n)))
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
    ContDiff ℝ r (fun z => movedCoord X x Q (V z) Z) := by
  classical
  apply contDiff_pi.mpr
  intro y
  have hempty (z : D) : X.withFixed (X.regionOf x Q) ∅ (V z)
      (fun y => X.parent (V z) y) = X.withFixed (X.regionOf x Q) ∅ (V z)
      (fun i : X.fixed (X.regionOf x Q) ∅ => X.parent (V 0) i) := by
    funext a
    simp [StepOn.withFixed, StepOn.fixed, near_empty X]
  have hμ : ContDiff ℝ r (fun z => X.mu ⟨X.regionOf x Q, ∅, V z,
      X.withFixed (X.regionOf x Q) ∅ (V z) (fun y => X.parent (V z) y)⟩ y) := by
    simp only [hempty]
    exact TransferSmooth.mu_smooth X hg hc _ _
      (fun i => X.parent (V 0) i) V hV ⟨y, angleSites_free X x Q y⟩
  have hT : ContDiff ℝ r (fun z => (X.parent (V z) y : Amb n)) := hV _
  have ht : ContDiff ℝ r (fun z => tang (X.parent (V z) y : Amb n)
      (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i))) := by
    unfold tang
    exact contDiff_const.sub ((hT.inner ℝ contDiff_const).smul hT)
  unfold movedCoord tangentSample
  exact hμ.add (ht.const_smul _)

/-- Smoothness of the moved term as a function of output parameters at every fixed noise. -/
theorem movedIntegrand_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {r : ℕ} {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hc : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u) (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (E : Finset (EdgeOf G)) (f : Config G n → 𝕜) (N : ℝ)
    (hf : X.T.IsTermAt r X.u x Q E f N)
    (V : D → Config G' n) (hV : ∀ Y, ContDiff ℝ r (fun z => (V z Y : Amb n)))
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) :
    ContDiff ℝ r (fun z => X.movedIntegrand x Q E f (V z) Z) := by
  have h := (chartIntegrand_smooth X x Q V hV E f N hf hu).comp
    (contDiff_id.prodMk (movedCoord_smooth X x Q hg hc V hV Z))
  simpa only [Function.comp_def, id_eq,
    chartIntegrand_eq X x Q V E f hf.supp.2.1 hf.isLocal hK hcap] using h

end SigmaModel.Orbit
