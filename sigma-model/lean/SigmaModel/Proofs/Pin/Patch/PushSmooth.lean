module

public import SigmaModel.Proofs.Pin.Patch.ParamInverse
public import SigmaModel.Proofs.Pin.Patch.Horizontal

/-! PinPatchTensor, L4485–L4487 and L4526: ambient smoothness of the
two-index pushforward by the open parent-chart differential. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftFlatScore LiftUncutSmoothProof Filter
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

local notation "g" => spinNoise D.strength

@[expose] def rawCoordinates (u : AmbientPair D) : D.InputCoord → ℝ :=
  fun a => (g⁻¹ • spinProj (u (Sum.inr (D.chart.parent a.1))) (u (Sum.inl a.1)) : Amb n) a.2

theorem rawCoordinates_trace (p : Config (JointSite D) n) :
    rawCoordinates D (ambientConfig p) = D.chart.coordinates (p ∘ Sum.inl) (p ∘ Sum.inr) := rfl

theorem rawCoordinates_smooth : ContDiff ℝ (⊤ : ENat) (rawCoordinates D) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  apply contDiffAt_pi.mpr
  intro a
  have hv : ContDiffAt ℝ (⊤ : ENat)
      (fun u : AmbientPair D => u (Sum.inr (D.chart.parent a.1))) u :=
    (contDiff_apply ℝ _ _).contDiffAt
  have hq : ContDiffAt ℝ (⊤ : ENat) (fun u : AmbientPair D => u (Sum.inl a.1)) u :=
    (contDiff_apply ℝ _ _).contDiffAt
  exact (EuclideanSpace.proj a.2).contDiff.contDiffAt.comp _
    ((LiftUncutSmoothProof.spinProj_smooth hv hq).const_smul g⁻¹)

@[expose] def rawOpenRead (x : Fine D) (p : AmbientPair D × (D.InputCoord → ℝ)) : Amb n :=
  let v := p.1 (Sum.inr (D.chart.parent x))
  let t := spinProj v (siteVector x p.2)
  Real.sqrt (1 - g ^ 2 * ‖t‖ ^ 2) • v + g • t

theorem rawOpenRead_trace (p : Config (JointSite D) n) (z : D.InputCoord → ℝ) (x : Fine D) :
    rawOpenRead D x (ambientConfig p, z) = D.chart.openRead (p ∘ Sum.inr) z x := by
  have he : (spinChartProject (p (Sum.inr (D.chart.parent x))) z x : Amb n) =
      spinProj (p (Sum.inr (D.chart.parent x)) : Amb n) (siteVector x z) := by
    change spinProj _ (WithLp.toLp 2 fun j => z (x,j)) = _
    congr 1
    ext j
    simp [siteVector_apply]
  unfold rawOpenRead LiftChart.openRead spinGraphChart
  simp only [ambientConfig, Function.comp_apply]
  rw [Submodule.coe_smul, he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hn : ‖spinChartProject (p (Sum.inr (D.chart.parent x))) z x‖ =
      ‖spinProj (p (Sum.inr (D.chart.parent x)) : Amb n) (siteVector x z)‖ := by
    rw [← he]
    rfl
  rw [hn, show D.chart.strength = D.strength from rfl]

theorem rawOpenRead_smooth (x : Fine D) (p : AmbientPair D × (D.InputCoord → ℝ))
    (h : |g| * ‖spinProj (p.1 (Sum.inr (D.chart.parent x))) (siteVector x p.2)‖ < 1) :
    ContDiffAt ℝ (⊤ : ENat) (rawOpenRead D x) p := by
  let v := fun p : AmbientPair D × (D.InputCoord → ℝ) =>
    p.1 (Sum.inr (D.chart.parent x))
  let t := fun p : AmbientPair D × (D.InputCoord → ℝ) => spinProj (v p) (siteVector x p.2)
  have hv : ContDiffAt ℝ (⊤ : ENat) v p :=
    (contDiff_apply ℝ _ _).contDiffAt.comp _ contDiffAt_fst
  have ht : ContDiffAt ℝ (⊤ : ENat) t p :=
    LiftUncutSmoothProof.spinProj_smooth hv ((siteVector x).contDiff.contDiffAt.comp _
      contDiffAt_snd)
  have hp : 0 < 1 - g ^ 2 * ‖t p‖ ^ 2 := by
    have hh := (sq_lt_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one).mpr h
    rw [mul_pow, sq_abs, one_pow] at hh
    linarith
  exact (((contDiffAt_const.sub (contDiffAt_const.mul (ht.norm_sq ℝ))).sqrt
    hp.ne').smul hv).add (ht.const_smul _)

@[expose] def ambientPush (a : LiftLabel (Fine D) n) (j : D.InputCoord)
    (u : AmbientPair D) : ℝ :=
  open Classical in
  liftPlaneCoord a.2 (spinGenerator (u (Sum.inl a.1))
    (fderiv ℝ (fun z => rawOpenRead D a.1 (u,z)) (rawCoordinates D u) (Pi.single j 1)))

theorem ambientPush_trace (a : LiftLabel (Fine D) n) (j : D.InputCoord)
    (p : Config (JointSite D) n) :
    ambientPush D a j (ambientConfig p) =
      pushMatrix (p ∘ Sum.inl) (p ∘ Sum.inr) a j := by
  classical
  unfold ambientPush
  rw [rawCoordinates_trace]
  have he : (fun z => rawOpenRead D a.1 (ambientConfig p,z)) =
      fun z => D.chart.openRead (p ∘ Sum.inr) z a.1 :=
    funext fun z => rawOpenRead_trace D p z a.1
  rw [he]
  rfl

theorem ambientPush_smooth (H : AnalyticData D) (e : Sph n)
    (a : LiftLabel (Fine D) n) (j : D.InputCoord)
    (p : Config (JointSite D) n)
    (hc : LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr)) :
    ContDiffAt ℝ (⊤ : ENat) (ambientPush D a j) (ambientConfig p) := by
  classical
  let u := ambientConfig p
  let z := rawCoordinates D u
  have hg := noise_pos H.ready
  have hp : |g| * ‖spinProj (u (Sum.inr (D.chart.parent a.1))) (siteVector a.1 z)‖ < 1 := by
    rw [abs_of_pos hg]
    have hraw := raw_physical D (p ∘ Sum.inl) (p ∘ Sum.inr) a.1 hg.ne'
    rw [← rawCoordinates_trace D p] at hraw
    have he : g • siteVector a.1 z =
        spinProj (u (Sum.inr (D.chart.parent a.1))) (u (Sum.inl a.1)) := by
      change g • LiftFlat.coordinatesAt z a.1 =
        spinProj (u (Sum.inr (D.chart.parent a.1))) (u (Sum.inl a.1)) at hraw
      rw [← hraw]
      congr 1
      ext i
      simp [siteVector_apply, LiftFlat.coordinatesAt]
    have hnorm : ‖g • siteVector a.1 z‖ < 1 := by
      rw [he]
      have hs := ZonalWeighted.norm_sq_proj (p (Sum.inr (D.chart.parent a.1)))
        (p (Sum.inl a.1) : Amb n)
      rw [show ‖(p (Sum.inl a.1) : Amb n)‖ = 1 by simp] at hs
      have h := hc.2.1 a.1
      change 0 < inner ℝ (p (Sum.inr (D.chart.parent a.1)) : Amb n)
        (p (Sum.inl a.1) : Amb n) at h
      change ‖spinProj (p (Sum.inr (D.chart.parent a.1)) : Amb n)
          (p (Sum.inl a.1) : Amb n)‖ < 1
      change ‖spinProj (p (Sum.inr (D.chart.parent a.1)) : Amb n)
          (p (Sum.inl a.1) : Amb n)‖ ^ 2 =
        1 ^ 2 - inner ℝ (p (Sum.inr (D.chart.parent a.1)) : Amb n)
          (p (Sum.inl a.1) : Amb n) ^ 2 at hs
      nlinarith [sq_pos_of_pos h, norm_nonneg (spinProj
        (p (Sum.inr (D.chart.parent a.1)) : Amb n) (p (Sum.inl a.1) : Amb n))]
    have hq := LiftFlatProof.projection_norm (p (Sum.inr (D.chart.parent a.1)))
      (siteVector a.1 z)
    rw [norm_smul, Real.norm_of_nonneg hg.le] at hnorm
    exact (mul_le_mul_of_nonneg_left hq hg.le).trans_lt hnorm
  have hread := rawOpenRead_smooth D a.1 (u,z) hp
  let U := AmbientPair D
  let Z := D.InputCoord → ℝ
  let F := fun p : U × Z => rawOpenRead D a.1 p
  have hpar : ContDiffAt ℝ (⊤ : ENat) (fun v : U => (v, rawCoordinates D v)) u :=
    contDiffAt_id.prodMk (rawCoordinates_smooth D).contDiffAt
  have hf : ContDiffAt ℝ (⊤ : ENat) (fun v : U => fderiv ℝ F (v, rawCoordinates D v)) u :=
    (hread.fderiv_right (by simp)).comp u hpar
  let w : U × Z := (0, Pi.single j 1)
  have hv : ContDiffAt ℝ (⊤ : ENat) (fun v : U =>
      fderiv ℝ (fun z => rawOpenRead D a.1 (v,z)) (rawCoordinates D v) (Pi.single j 1)) u := by
    refine (hf.clm_apply (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat)
      (fun _ : U => w) u)).congr_of_eventuallyEq ?_
    have hread₁ : ContDiffAt ℝ 1 F (u,z) := hread.of_le (by simp)
    have hd : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ F (v, rawCoordinates D v) :=
      hpar.continuousAt.tendsto.eventually
        ((hread₁.eventually (by simp)).mono (fun p hp => hp.differentiableAt (by simp)))
    filter_upwards [hd] with v hv
    have hv' := hv.hasFDerivAt.comp (rawCoordinates D v)
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    change (fderiv ℝ (F ∘ Prod.mk v) (rawCoordinates D v)) (Pi.single j 1) = _
    rw [hv'.fderiv]
    rfl
  have hq : ContDiffAt ℝ (⊤ : ENat) (fun v : U => v (Sum.inl a.1)) u :=
    (contDiff_apply ℝ _ _).contDiffAt
  unfold ambientPush liftPlaneCoord spinMatrix
  have h : ContDiffAt ℝ (⊤ : ENat) (fun v : U =>
      spinGenerator (v (Sum.inl a.1))
        (fderiv ℝ (fun z => rawOpenRead D a.1 (v,z)) (rawCoordinates D v) (Pi.single j 1))
        (EuclideanSpace.single a.2.1.1 1)) u := by
    simp only [LocFreeMoment.spinGenerator_apply]
    exact ((hq.inner ℝ contDiffAt_const).smul hv).sub
      ((hv.inner ℝ contDiffAt_const).smul hq)
  exact (EuclideanSpace.proj a.2.1.2).contDiff.contDiffAt.comp u h

end

end SigmaModel.PinPatch
