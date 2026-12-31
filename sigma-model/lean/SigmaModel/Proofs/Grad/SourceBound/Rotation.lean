module

public import SigmaModel.Proofs.Grad.SourceBound.Potential
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow

/-!
# GradSourceBound, rotation invariance of the source
P2:L3146 and P2:L3152–3155. A common ambient rotation has zero derivative.
Rotating the frames on the right is equivalent to rotating the input coordinates.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad GradCompactLift
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}

private theorem hat_iso {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (u : Amb n) :
    hat (R u) = R (hat u) := by simp only [hat, R.norm_map, map_smul]

theorem pred_rotate (v : g.Y → Amb (d+1)) (R : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (x : g.X) : predP D (fun Y => R (v Y)) x = R (predP D v x) := by
  simp only [predP, hat_iso, ← map_smul, ← map_sum]

theorem remainder_rotate (h : Base D V E)
    (hU : ∀ R q, q ∈ chart D.tests.τ → D.incoming.U (rotConfig R q) = D.incoming.U q)
    (R : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)) (z : EuclidCoords g.X d) :
    remainder D (((fun Y => R (V Y)), fun x =>
      R.toContinuousLinearEquiv.toContinuousLinearMap.comp (h.frameMap x)), cuts D z) =
      remainder D (h.baseParam, cuts D z) := by
  let p : Param g d := ((fun Y => R (V Y)), fun x =>
    R.toContinuousLinearEquiv.toContinuousLinearMap.comp (h.frameMap x))
  have hq (x : g.X) : qc D p (cuts D z) x = R (qc D h.baseParam (cuts D z) x) := by
    simp only [qc, p, pred_rotate, Base.baseParam, ContinuousLinearMap.comp_apply,
      map_add, map_smul]
    rfl
  have hn (x : g.X) : ‖qc D h.baseParam (cuts D z) x‖ = 1 := by
    rw [h.qc_base]
    exact (h.inside z).1 x
  let q : Config g.X (d+1) := fun x => ⟨qc D h.baseParam (cuts D z) x,
    mem_sphere_zero_iff_norm.mpr (hn x)⟩
  have hc : q ∈ chart D.tests.τ := by
    have hq0 (x : g.X) : (q x : Amb (d+1)) = D.q V E z x := congrFun (h.qc_base z) x
    have hh := (mem_ambientChart_chart _ _).mp (h.inside z).2
    intro e
    have he := hh.2 e
    rw [← hq0, ← hq0, hat_eq_self (norm_config q _), hat_eq_self (norm_config q _)] at he
    exact he.trans (by linarith [h.tau])
  have hU0 : normalizedExtension D.incoming.U (qc D h.baseParam (cuts D z)) =
      D.incoming.U q := normalizedExtension_config _ q
  have hU1 : normalizedExtension D.incoming.U (qc D p (cuts D z)) = D.incoming.U q := by
    have he : qc D p (cuts D z) = fun x => (rotConfig R q x : Amb (d+1)) := funext hq
    rw [he, normalizedExtension_config, hU R q hc]
  have hN : noiseP D p (cuts D z) = noiseP D h.baseParam (cuts D z) := by
    unfold noiseP
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hq, p, Base.baseParam, hat_iso, ← map_smul, ← map_sum, ← map_sub, R.norm_map]
  have hQ : D.quad (fun x => p.2 x) (cuts D z) =
      D.quad (fun x => h.baseParam.2 x) (cuts D z) := by
    unfold ConditionalData.quad
    simp only [p, Base.baseParam, ContinuousLinearMap.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      congrArg (_ * ·) (R.inner_map_map _ _)
  change remainder D (p, cuts D z) = _
  unfold remainder coreA
  rw [hU1, hU0, hN, hQ]

theorem exp_derivative {n : ℕ} (A : Amb n →L[ℝ] Amb n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
  simpa only [Bg.rotationExp_zero, mul_one] using hasDerivAt_exp_smul_const' A (0 : ℝ)

private theorem left_path_deriv (h : Base D V E)
    (A : Amb (d+1) →L[ℝ] Amb (d+1)) :
    HasDerivAt (fun t : ℝ => ((fun Y => NormedSpace.exp (t • A) (V Y)), fun x =>
      (NormedSpace.exp (t • A) : Amb (d+1) →L[ℝ] Amb (d+1)).comp (h.frameMap x)))
      ((fun Y => A (V Y)), fun x => A.comp (h.frameMap x)) 0 := by
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr
    intro Y
    simpa only [Bg.rotationExp_zero, one_apply_eq_self]
      using Bg.hasDerivAt_rotationExp_apply A 0 (V Y)
  · apply hasDerivAt_pi.mpr
    intro x
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using
      (exp_derivative A).clm_comp (hasDerivAt_const (0 : ℝ) (h.frameMap x))

private theorem derivative_path {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {R : F × G → ℝ}
    {f : ℝ → F} {v p : F} {c : G} (hf : HasDerivAt f v 0) (hf0 : f 0 = p)
    (hR : DifferentiableAt ℝ R (p,c)) :
    HasDerivAt (fun t => R (f t,c)) (fderiv ℝ R (p,c) (v,0)) 0 := by
  have hs : DifferentiableAt ℝ R (f 0,c) := by rwa [hf0]
  have he := hs.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf.prodMk (hasDerivAt_const (0 : ℝ) c))
  simpa only [hf0, Function.comp_def] using he

theorem Base.dotRem_rotation (h : Base D V E)
    (hU : ∀ R q, q ∈ chart D.tests.τ → D.incoming.U (rotConfig R q) = D.incoming.U q)
    (A : Amb (d+1) →L[ℝ] Amb (d+1)) (hA : Bg.SpinSkew A) (z : EuclidCoords g.X d) :
    h.dotRem ((fun Y => A (V Y)), fun x => A.comp (h.frameMap x)) z = 0 := by
  let f (t : ℝ) : Param g d :=
    ((fun Y => NormedSpace.exp (t • A) (V Y)), fun x =>
      (NormedSpace.exp (t • A) : Amb (d+1) →L[ℝ] Amb (d+1)).comp (h.frameMap x))
  have hf : HasDerivAt f ((fun Y => A (V Y)), fun x => A.comp (h.frameMap x)) 0 :=
    left_path_deriv h A
  have hf0 : f 0 = h.baseParam := by
    simp only [f, Base.baseParam, Bg.rotationExp_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply]
  have h1 : HasDerivAt (fun t => remainder D (f t,cuts D z))
      (h.dotRem ((fun Y => A (V Y)), fun x => A.comp (h.frameMap x)) z) 0 :=
    derivative_path hf hf0 ((h.remainder_smoothAt z).differentiableAt (by simp))
  have he (t : ℝ) : remainder D (f t, cuts D z) = remainder D (h.baseParam, cuts D z) :=
    remainder_rotate h hU (Bg.rotationExpIso A hA t) z
  have hd : HasDerivAt (fun t => remainder D (f t, cuts D z)) 0 0 := by
    simp only [he]
    exact hasDerivAt_const _ _
  exact h1.unique hd

/-- A sitewise orthogonal change of coordinates can be passed through the radial cutoff. -/
theorem remainder_right (p : Param g d) (R : g.X → Amb d ≃ₗᵢ[ℝ] Amb d)
    (z : EuclidCoords g.X d) :
    remainder D ((p.1, fun x => (p.2 x).comp
      (R x).toContinuousLinearEquiv.toContinuousLinearMap), cuts D z) =
      remainder D (p, fun x => cutCoord D.trunc D.tests.τ (R x (euclidSite z x))) := by
  let c := fun x => cutCoord D.trunc D.tests.τ (R x (euclidSite z x))
  let p' : Param g d :=
    (p.1, fun x => (p.2 x).comp (R x).toContinuousLinearEquiv.toContinuousLinearMap)
  have he (x : g.X) : c x = R x (cuts D z x) := by
    simp only [c, cuts, cutCoord, (R x).norm_map, map_smul]
  have hq (x : g.X) : qc D p' (cuts D z) x = qc D p c x := by
    simp only [qc, p', he, (R x).norm_map, ContinuousLinearMap.comp_apply]
    rfl
  change remainder D (p', cuts D z) = remainder D (p, c)
  unfold remainder noiseP coreA ConditionalData.quad
  rw [show qc D p' (cuts D z) = qc D p c from funext hq]
  simp only [p', he, LinearIsometryEquiv.norm_map, ContinuousLinearMap.comp_apply]
  rfl

@[expose] def remainderZ (D : ConditionalData g d)
    (p : Param g d × EuclidCoords g.X d) : ℝ :=
  remainder D (p.1, cuts D p.2)

theorem Base.remainderZ_smoothAt (h : Base D V E) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (remainderZ D) (h.baseParam, z) :=
  (h.remainder_smoothAt z).comp (h.baseParam, z)
    (contDiff_fst.prodMk (h.cuts_smooth.comp contDiff_snd)).contDiffAt

theorem Base.remainderZ_frame_deriv (h : Base D V E) (v : Param g d)
    (z : EuclidCoords g.X d) :
    fderiv ℝ (remainderZ D) (h.baseParam, z) (v, 0) = h.dotRem v z := by
  let f : Param g d × EuclidCoords g.X d → Param g d × (g.X → Amb d) :=
    fun p => (p.1, cuts D p.2)
  have hf : DifferentiableAt ℝ f (h.baseParam, z) :=
    ((contDiff_fst.prodMk (h.cuts_smooth.comp contDiff_snd)).differentiable (by simp)) _
  have hfd : fderiv ℝ f (h.baseParam,z) (v,0) = (v,0) := by
    have hs : HasFDerivAt Prod.snd
        (ContinuousLinearMap.snd ℝ (Param g d) (EuclidCoords g.X d)) (h.baseParam,z) :=
      hasFDerivAt_snd
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := (h.baseParam,z))).prodMk
      ((h.cuts_smooth.differentiable (by simp) z).hasFDerivAt.comp (h.baseParam,z) hs)
    change DFunLike.coe (fderiv ℝ f (h.baseParam,z)) (v,0) = _
    rw [show fderiv ℝ f (h.baseParam,z) = _ from hh.fderiv]
    simp
  have he := ConditionalInterpolation.first_comp
    (H := remainder D) (Q := f) ((h.remainder_smoothAt z).differentiableAt (by simp)) hf (v,0)
  exact he.trans (by simp only [hfd]; rfl)

private theorem right_frame_path (h : Base D V E) (Ω : g.X → Amb d →L[ℝ] Amb d) :
    HasDerivAt (fun t : ℝ => (h.baseParam.1, fun x =>
      (h.frameMap x).comp (NormedSpace.exp (t • Ω x))))
      (0, fun x => (h.frameMap x).comp (Ω x)) 0 := by
  apply (hasDerivAt_const (0 : ℝ) h.baseParam.1).prodMk
  apply hasDerivAt_pi.mpr
  intro x
  simpa only [ContinuousLinearMap.zero_comp, zero_add] using
    (hasDerivAt_const (0 : ℝ) (h.frameMap x)).clm_comp (exp_derivative (Ω x))

private theorem right_coordinate_path (Ω : g.X → Amb d →L[ℝ] Amb d)
    (z : EuclidCoords g.X d) :
    HasDerivAt (fun t : ℝ => fun c : EuclidCoord g.X d =>
      (NormedSpace.exp (t • Ω c.1) : Amb d →L[ℝ] Amb d) (euclidSite z c.1) c.2)
      (fun c => Ω c.1 (euclidSite z c.1) c.2) 0 := by
  apply hasDerivAt_pi.mpr
  intro c
  have h1 := Bg.hasDerivAt_rotationExp_apply (Ω c.1) 0 (euclidSite z c.1)
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) c.2).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [Bg.rotationExp_zero, one_apply_eq_self] at hp
  exact hp

theorem Base.dotRem_right (h : Base D V E)
    (Ω : g.X → Amb d →L[ℝ] Amb d) (hΩ : ∀ x, Bg.SpinSkew (Ω x))
    (z : EuclidCoords g.X d) :
    h.dotRem (0, fun x => (h.frameMap x).comp (Ω x)) z =
      fderiv ℝ (fun w => remainderZ D (h.baseParam, w)) z
        (fun c => Ω c.1 (euclidSite z c.1) c.2) := by
  let f (t : ℝ) : Param g d := (h.baseParam.1, fun x =>
    (h.frameMap x).comp (NormedSpace.exp (t • Ω x)))
  let Z (t : ℝ) : EuclidCoords g.X d :=
    fun c => (NormedSpace.exp (t • Ω c.1) : Amb d →L[ℝ] Amb d) (euclidSite z c.1) c.2
  have hf : HasDerivAt f (0, fun x => (h.frameMap x).comp (Ω x)) 0 :=
    right_frame_path h Ω
  have hf0 : f 0 = h.baseParam := by
    simp only [f, Bg.rotationExp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    rfl
  have hZ : HasDerivAt Z (fun c => Ω c.1 (euclidSite z c.1) c.2) 0 :=
    right_coordinate_path Ω z
  have hZ0 : Z 0 = z := by
    funext c
    simp only [Z, Bg.rotationExp_zero, one_apply_eq_self]
    rfl
  have hder1 : HasDerivAt (fun t => remainderZ D (f t,z))
      (fderiv ℝ (remainderZ D) (h.baseParam,z) ((0, fun x => (h.frameMap x).comp (Ω x)),0)) 0 :=
    derivative_path hf hf0 ((h.remainderZ_smoothAt z).differentiableAt (by simp))
  let Rz (w : EuclidCoords g.X d) := remainderZ D (h.baseParam,w)
  have hr : DifferentiableAt ℝ Rz (Z 0) := by
    rw [hZ0]
    exact DifferentiableAt.comp (f := fun w : EuclidCoords g.X d => (h.baseParam,w)) z
      ((h.remainderZ_smoothAt z).differentiableAt (by simp))
      ((contDiff_const.prodMk contDiff_id).differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0) z)
  have hder2 := hr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hZ
  have he : (fun t => remainderZ D (f t,z)) = fun t => remainderZ D (h.baseParam,Z t) := by
    funext t
    let R (x : g.X) := Bg.rotationExpIso (Ω x) (hΩ x) t
    have hsite (x : g.X) : euclidSite (Z t) x = R x (euclidSite z x) := by
      ext j
      rfl
    unfold remainderZ
    rw [show cuts D (Z t) = fun x => cutCoord D.trunc D.tests.τ (R x (euclidSite z x)) from
      funext fun x => congrArg (cutCoord D.trunc D.tests.τ) (hsite x)]
    exact remainder_right h.baseParam R z
  have hd : (fun t => remainderZ D (f t,z)) =ᶠ[nhds 0]
      (fun t => remainderZ D (h.baseParam,Z t)) := Filter.Eventually.of_forall (congrFun he)
  have h1 := hder1.deriv
  have h2 := hder2.deriv
  rw [hZ0] at h2
  rw [← h.remainderZ_frame_deriv, ← h1]
  change deriv (fun t => remainderZ D (f t,z)) 0 = fderiv ℝ Rz z _
  rw [← h2]
  exact hd.deriv_eq

end

end SigmaModel.GradSourceBound





