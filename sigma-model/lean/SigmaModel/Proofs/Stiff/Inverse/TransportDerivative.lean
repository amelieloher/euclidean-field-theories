module

public import SigmaModel.Proofs.Stiff.Inverse.Gauge
public import SigmaModel.Proofs.Stiff.Interpolation.Forms
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow

/-!
# ConditionalInverse: frame and rotation derivatives as continuous linear maps
P2:L2465 and P2:L2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

/-- Transport a linear reading by the shortest rotation of the normal vector. -/
@[expose] def transportFrame {d : ℕ} (T U : Amb (d+1)) (e : Amb d →L[ℝ] Amb (d+1)) :
    Amb d →L[ℝ] Amb (d+1) :=
  e - (((1 + ⟪T,U⟫)⁻¹) • ((innerSL ℝ U).comp e)).smulRight (T+U)

theorem transportFrame_apply {d : ℕ} (T U : Amb (d+1))
    (e : Amb d →L[ℝ] Amb (d+1)) (u : Amb d) :
    transportFrame T U e u = transport T U (e u) := by
  simp only [transportFrame, transport, sub_apply, smulRight_apply, smul_apply, comp_apply,
    smul_eq_mul, innerSL_apply_apply, div_eq_inv_mul]

private theorem normalCoefficient_derivative {d : ℕ} {T T' : Amb (d+1)}
    {tpath : ℝ → Amb (d+1)} (hp : HasDerivAt tpath T' 0) (hp₀ : tpath 0 = T)
    (hT : ‖T‖ = 1) (e : Amb d →L[ℝ] Amb (d+1)) (he : ∀ u, ⟪T,e u⟫ = 0) :
    HasDerivAt (fun t => (1 + ⟪T,tpath t⟫)⁻¹ • ((innerSL ℝ (tpath t)).comp e))
      ((2 : ℝ)⁻¹ • ((innerSL ℝ T').comp e)) 0 := by
  let B : Amb (d+1) →L[ℝ] Amb d →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (Amb d) (Amb (d+1)) ℝ).flip e).comp (innerSL ℝ)
  have hB₀ : B (tpath 0) = 0 := by
    rw [hp₀]
    ext u
    exact he u
  have hn : HasDerivAt (fun t => B (tpath t)) (B T') 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 hp
  have hden : HasDerivAt (fun t => 1 + ⟪T,tpath t⟫) ⟪T,T'⟫ 0 :=
    ((innerSL ℝ T).hasFDerivAt.comp_hasDerivAt 0 hp).const_add 1
  have hden₀ : (1 : ℝ) + ⟪T,tpath 0⟫ = 2 := by
    rw [hp₀, real_inner_self_eq_norm_sq, hT]
    norm_num
  have hi : HasDerivAt (fun t => (1 + ⟪T,tpath t⟫)⁻¹)
      (-⟪T,T'⟫ / (1 + ⟪T,tpath 0⟫)^2) 0 :=
    hden.inv (by rw [hden₀]; norm_num)
  have hs := hi.smul hn
  simp only [hB₀, hden₀, smul_zero, add_zero] at hs
  exact hs

private theorem smulRight_deriv_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X →L[ℝ] ℝ} {g : ℝ → Y}
    {a : X →L[ℝ] ℝ} {b : Y} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (h₀ : f 0 = 0) :
    HasDerivAt (fun t => (f t).smulRight (g t)) (a.smulRight (g 0)) 0 := by
  let M : (X →L[ℝ] ℝ) →L[ℝ] Y →L[ℝ] X →L[ℝ] Y :=
    ContinuousLinearMap.smulRightL ℝ X Y
  have hM : HasFDerivAt (⇑M) M (f 0) := M.hasFDerivAt
  have hd := HasFDerivAt.comp_hasDerivAt (f := f) (l := ⇑M) (l' := M) (0 : ℝ) hM hf
  have hh := hd.clm_apply hg
  simpa only [Function.comp_apply, h₀, map_zero, zero_apply, add_zero, M,
    ContinuousLinearMap.smulRightL_apply_apply] using hh

private theorem smulRight_half {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (c : X →L[ℝ] ℝ) (v : Y) :
    ((2 : ℝ)⁻¹ • c).smulRight (v + v) = c.smulRight v := by
  ext a
  change ((2 : ℝ)⁻¹ * c a) • (v+v) = c a • v
  rw [← two_smul ℝ v, smul_smul, show (2 : ℝ)⁻¹ * c a * 2 = c a by ring]

/-- Only the normal part of the frame is differentiated by shortest transport. -/
theorem transportFrame_derivative {d : ℕ} {T T' : Amb (d+1)}
    {tpath : ℝ → Amb (d+1)} (hp : HasDerivAt tpath T' 0) (hp₀ : tpath 0 = T)
    (hT : ‖T‖ = 1) (e : Amb d →L[ℝ] Amb (d+1)) (he : ∀ u, ⟪T,e u⟫ = 0) :
    HasDerivAt (fun t => transportFrame T (tpath t) e)
      (-(((innerSL ℝ T').comp e).smulRight T)) 0 := by
  let u : ℝ → Amb d →L[ℝ] ℝ := fun t =>
    (1 + ⟪T,tpath t⟫)⁻¹ • ((innerSL ℝ (tpath t)).comp e)
  let du := (2 : ℝ)⁻¹ • ((innerSL ℝ T').comp e)
  have hs : HasDerivAt u du 0 := normalCoefficient_derivative hp hp₀ hT e he
  have hu : u 0 = 0 := by
    ext a
    simp only [u, hp₀, smul_apply, comp_apply, innerSL_apply_apply, he, smul_zero, zero_apply]
  have h := (smulRight_deriv_zero hs (hp.const_add T) hu).const_sub e
  change HasDerivAt (fun t => transportFrame T (tpath t) e)
    (-(du.smulRight (T + tpath 0))) 0 at h
  rw [hp₀, smulRight_half] at h
  exact h

/-- Placing the skew variation in coordinate space makes it a sitewise linear field. -/
@[expose] def gaugeField {g : Grid} {d : ℕ} (A : g.X → Amb d →L[ℝ] Amb d) :
    EuclidCoords g.X d →L[ℝ] EuclidCoords g.X d :=
  ContinuousLinearMap.pi fun c =>
    (ContinuousLinearMap.proj c.2).comp ((PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
      |>.comp ((A c.1).comp (ConditionalInterpolation.siteL c.1)))

theorem gaugeField_apply {g : Grid} {d : ℕ} (A : g.X → Amb d →L[ℝ] Amb d)
    (z : EuclidCoords g.X d) (c : EuclidCoord g.X d) :
    gaugeField A z c = A c.1 (euclidSite z c.1) c.2 := rfl

theorem orthogonal_coordinate_derivative {g : Grid} {d : ℕ} (A : g.X → Amb d →L[ℝ] Amb d)
    (hA : ∀ x, Bg.SpinSkew (A x)) (z : EuclidCoords g.X d) :
    HasDerivAt (fun t => frameCoords (fun x => Bg.rotationExpIso (A x) (hA x) t) z)
      (gaugeField A z) 0 := by
  apply hasDerivAt_pi.mpr
  intro c
  have hh := Bg.hasDerivAt_rotationExp_apply (A c.1) 0 (euclidSite z c.1)
  rw [Bg.rotationExp_zero, one_apply_eq_self] at hh
  exact ((ContinuousLinearMap.proj c.2).comp
    (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0 hh

end

end SigmaModel.ConditionalInverse
