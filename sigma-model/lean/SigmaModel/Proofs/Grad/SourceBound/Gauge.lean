module

public import SigmaModel.Proofs.Grad.SourceBound.Short
public import SigmaModel.Proofs.Grad.SourceBound.Rotation
public import SigmaModel.Proofs.Grad.SourceBound.LocalFrames
public import SigmaModel.Proofs.Grad.SourceBound.JetCalculus
public import SigmaModel.Proofs.Stiff.Inverse.Centre
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# GradSourceBound, the localized gauge decomposition
P2:L3146–3156. Subtract the common ambient generator and compare the moving
frame to shortest transport. Their remaining difference acts on the coordinates.
-/

public section

namespace SigmaModel.GradSourceBound

open Compact Stiff Grad GradCompactLift Filter ConditionalInterpolation
open scoped Topology

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}
variable (h : Base D V E)

theorem pred_deriv_rotation (A : Amb (d+1) →L[ℝ] Amb (d+1)) (hA : Bg.SpinSkew A)
    (x : g.X) :
    fderiv ℝ (fun v => predP D v x) h.baseParam.1 (fun Y => A (V Y)) = A (D.pred V x) := by
  let v (t : ℝ) (Y : g.Y) := (NormedSpace.exp (t • A) : Amb (d+1) →L[ℝ] Amb (d+1)) (V Y)
  have hv : HasDerivAt v (fun Y => A (V Y)) 0 := by
    refine hasDerivAt_pi.mpr fun Y => ?_
    simpa only [v, Bg.rotationExp_zero, one_apply_eq_self] using
      Bg.hasDerivAt_rotationExp_apply A 0 (V Y)
  have hv0 : v 0 = h.baseParam.1 := by simp [v, Bg.rotationExp_zero, Base.baseParam]
  have hs : DifferentiableAt ℝ (fun v => predP D v x) (v 0) := by
    rw [hv0]
    exact (predP_smoothAt h x).differentiableAt (by simp)
  have hh := hs.hasFDerivAt.comp_hasDerivAt 0 hv
  have he (t : ℝ) : predP D (v t) x = NormedSpace.exp (t • A) (D.pred V x) := by
    let R := Bg.rotationExpIso A hA t
    have hh' := pred_rotate (D := D) h.baseParam.1 R x
    rw [predP_base] at hh'
    exact hh'
  have hh' : HasDerivAt (fun t => predP D (v t) x) (A (D.pred V x)) 0 := by
    simp only [he]
    simpa only [Bg.rotationExp_zero, one_apply_eq_self] using
      Bg.hasDerivAt_rotationExp_apply A 0 (D.pred V x)
  simpa only [hv0] using hh.unique hh'

theorem pred_deriv_variation (w : g.Y → Amb (d+1)) (x : g.X) :
    deriv (fun t => normalizedExtension (fun V' => D.pred V' x)
      ((gradVariation D V E w).field V t)) 0 =
      fderiv ℝ (fun v => predP D v x) h.baseParam.1 w := by
  let v (t : ℝ) := h.baseParam.1 + t • w
  have hv : HasDerivAt v w 0 := by
    simpa only [v, id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add h.baseParam.1
  have hv0 : v 0 = h.baseParam.1 := by simp [v]
  have hs : DifferentiableAt ℝ (fun v => predP D v x) (v 0) := by
    rw [hv0]
    exact (predP_smoothAt h x).differentiableAt (by simp)
  have hh := hs.hasFDerivAt.comp_hasDerivAt 0 hv
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ Y, v t Y ≠ 0 := by
    rw [eventually_all]
    intro Y
    refine ((continuous_apply Y).continuousAt.comp (f := v) hv.continuousAt).eventually_ne ?_
    simp only [Function.comp_apply, hv0]
    exact ne_zero_of_norm_one (norm_config V Y)
  have he' : (fun t => normalizedExtension (fun V' => D.pred V' x)
      ((gradVariation D V E w).field V t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => predP D (v t) x) := by
    filter_upwards [he] with t ht
    change normalizedExtension (fun V' => D.pred V' x) (v t) = _
    rw [normalizedExtension_of _ ht]
    rfl
  exact he'.deriv_eq.trans (by simpa only [hv0, Function.comp_def] using hh.deriv)

@[expose] def turn (A : Amb (d+1) →L[ℝ] Amb (d+1)) (x : g.X) : Amb d →L[ℝ] Amb d :=
  (h.frameMap x).adjoint.comp (A.comp (h.frameMap x))

theorem turn_skew (A : Amb (d+1) →L[ℝ] Amb (d+1)) (hA : Bg.SpinSkew A) (x : g.X) :
    Bg.SpinSkew (turn h A x) := by
  intro u v
  simp only [turn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  exact hA _ _

theorem turn_bound (A : Amb (d+1) →L[ℝ] Amb (d+1)) (x : g.X) :
    ‖turn h A x‖ ≤ ‖A‖ := by
  have hF : ‖h.frameMap x‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    obtain ⟨e,he⟩ := (h.frame x).2.1
    rw [h.frameMap_apply, he, e.norm_map, one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_mul hF (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    zero_le_one).trans (by simpa only [one_mul] using mul_le_of_le_one_right (norm_nonneg A) hF)

private theorem frame_projection (x : g.X) (w : Amb (d+1)) :
    h.frameMap x ((h.frameMap x).adjoint w) =
      w - inner ℝ (D.pred V x) w • D.pred V x := by
  let T := D.pred V x
  let q : Config g.X (d+1) := fun y => ⟨D.pred V y,
    mem_sphere_zero_iff_norm.mpr (h.frame y).1⟩
  let s := w - inner ℝ T w • T
  have hs : inner ℝ T s = 0 := by
    simp only [s, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, T,
      (h.frame x).1, one_pow, mul_one, sub_self]
  let s' : Bg.SpinTangent (q x) :=
    ⟨s, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hs⟩
  obtain ⟨a,ha⟩ := ConditionalInverse.frame_surjective_tangent (T := q) h.frame x s'
  change E x a = s at ha
  have hturn : (h.frameMap x).adjoint w = a := by
    obtain ⟨e,he⟩ := (h.frame x).2.1
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, h.frameMap_apply, ← e.inner_map_map a v,
      ← he, ha, inner_sub_left, real_inner_smul_left, (h.frame x).2.2 v, mul_zero, sub_zero]
  rw [hturn, h.frameMap_apply, ha]

private theorem frame_split (A : Amb (d+1) →L[ℝ] Amb (d+1)) (hA : Bg.SpinSkew A)
    (x : g.X) (u : Amb d) :
    A (h.frameMap x u) =
      -inner ℝ (A (D.pred V x)) (E x u) • D.pred V x + h.frameMap x (turn h A x u) := by
  unfold turn
  simp only [ContinuousLinearMap.comp_apply]
  have he : inner ℝ (D.pred V x) (A (E x u)) =
      -inner ℝ (A (D.pred V x)) (E x u) :=
    (real_inner_comm _ _).trans ((hA _ _).trans (congrArg Neg.neg (real_inner_comm _ _)))
  rw [frame_projection, h.frameMap_apply, he]
  abel

theorem shortParam_deriv (w : g.Y → Amb (d+1)) :
    fderiv ℝ (shortParam h) h.baseParam.1 w =
      (w, fun x => fderiv ℝ (fun v => shortFrame h v x) h.baseParam.1 w) := by
  let v := h.baseParam.1
  have hs : ∀ x, DifferentiableAt ℝ (fun v => shortFrame h v x) v := fun x =>
    (shortFrame_smoothAt h x).differentiableAt (by simp)
  have hf : HasFDerivAt (shortParam h)
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.pi fun x =>
        fderiv ℝ (fun v => shortFrame h v x) v)) v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_pi.mpr fun x => (hs x).hasFDerivAt)
  rw [hf.fderiv]
  rfl

theorem localized_remainder
    (w : g.Y → Amb (d+1)) (A : Amb (d+1) →L[ℝ] Amb (d+1)) (hA : Bg.SpinSkew A)
    (hU : ∀ R q, q ∈ chart D.tests.τ → D.incoming.U (rotConfig R q) = D.incoming.U q)
    (k : g.X → Amb (d+1) →L[ℝ] Amb (d+1)) (hk : ∀ x, Bg.SpinSkew (k x))
    (hpred : ∀ x u, inner ℝ (fderiv ℝ (fun s => predP D s x) h.baseParam.1 w) (E x u) =
      inner ℝ (k x (D.pred V x)) (E x u))
    (z : EuclidCoords g.X d) :
    let Ω := fun x => turn h (k x-A) x
    let v := w - fun Y => A (V Y)
    h.dotRem (w, fun x => (k x).comp (h.frameMap x)) z =
      fderiv ℝ (shortRem D V E) (h.baseParam.1,z)
        (v, fun c => Ω c.1 (euclidSite z c.1) c.2) := by
  intro Ω v
  have hk' (x : g.X) : Bg.SpinSkew (k x-A) := by
    intro u t
    simp only [sub_apply, inner_sub_left, inner_sub_right, hk x u t, hA u t]
    ring
  have hsub : (w, fun x => (k x).comp (h.frameMap x)) =
      (v, fun x => (k x-A).comp (h.frameMap x)) +
        ((fun Y => A (V Y)), fun x => A.comp (h.frameMap x)) := by
    apply Prod.ext
    · change w = (w - fun Y => A (V Y)) + _
      exact (sub_add_cancel _ _).symm
    · funext x
      apply ContinuousLinearMap.ext
      intro u
      change _ = ((k x-A).comp (h.frameMap x)) u + (A.comp (h.frameMap x)) u
      simp only [ContinuousLinearMap.comp_apply, sub_apply, sub_add_cancel]
  have hsplit : (v, fun x => (k x-A).comp (h.frameMap x)) =
      fderiv ℝ (shortParam h) h.baseParam.1 v + (0, fun x => (h.frameMap x).comp (Ω x)) := by
    rw [shortParam_deriv]
    apply Prod.ext
    · exact (add_zero _).symm
    · funext x
      apply ContinuousLinearMap.ext
      intro u
      change (k x-A) (h.frameMap x u) =
        fderiv ℝ (fun s => shortFrame h s x) h.baseParam.1 v u + h.frameMap x (Ω x u)
      rw [frame_split h _ (hk' x), shortFrame_deriv]
      congr 2
      unfold v
      rw [map_sub, pred_deriv_rotation h A hA, sub_apply, inner_sub_left, inner_sub_left, hpred]
  have hlin (v₁ v₂ : Param g d) : h.dotRem (v₁+v₂) z = h.dotRem v₁ z + h.dotRem v₂ z := by
    unfold Base.dotRem
    rw [show (v₁+v₂,(0 : g.X → Amb d)) = (v₁,0)+(v₂,0) from Prod.ext rfl (zero_add _).symm]
    exact map_add _ _ _
  rw [hsub, hlin, Base.dotRem_rotation h hU A hA, add_zero, hsplit, hlin,
    ← shortRem_coarse h z v, Base.dotRem_right h Ω (fun x => turn_skew h _ (hk' x) x)]
  have he : (fun w => remainderZ D (h.baseParam,w)) =
      (fun w => shortRem D V E (h.baseParam.1,w)) :=
    funext fun u => (shortRem_base h u).symm
  rw [he, deriv_slice ((shortRem_smoothAt h z).differentiableAt (by simp)), ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

end

end SigmaModel.GradSourceBound

