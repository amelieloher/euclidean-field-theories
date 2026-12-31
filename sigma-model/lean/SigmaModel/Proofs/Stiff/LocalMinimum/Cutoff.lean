module

public import SigmaModel.Proofs.Stiff.LocalMinimum.Coordinates
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Sitewise cutoff for ConditionalLocalMinimum
P2:L2465–2472 and L2536. The cutoff and its first derivative act separately at each site.
-/

public section

open ContinuousLinearMap Filter
open scoped Topology ENat Matrix

namespace SigmaModel.ConditionalLocalMinimum

open Compact Stiff

noncomputable section

private theorem cut_compact {d : ℕ} (χ : PassProfile (1/32) (1/16)) :
    HasCompactSupport (cutCoord (d := d) χ 1) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/16))
  intro z hz
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  by_contra! h
  apply hz
  rw [cutCoord, div_one, χ.zero _ h.le, zero_smul]

theorem cut_derivative_bound {d : ℕ} (χ : PassProfile (1/32) (1/16)) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ z : Amb d,
      ‖fderiv ℝ (cutCoord χ τ) z‖ ≤ C := by
  have hs := cutCoord_smooth (d := d) χ one_pos
  have hc := (cut_compact (d := d) χ).fderiv (𝕜 := ℝ)
  have hh : Continuous (fderiv ℝ (cutCoord (d := d) χ 1)) :=
    (hs.fderiv_right (m := 0) (by simp)).continuous
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hh
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro τ hτ z
  have h : (cutCoord χ τ : Amb d → Amb d) = fun u => τ • cutCoord χ 1 (τ⁻¹ • u) := by
    funext u
    simp [cutCoord, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.le,
      div_eq_inv_mul, smul_smul, mul_left_comm τ, hτ.ne']
  let S : Amb d →L[ℝ] Amb d := τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)
  change cutCoord χ τ = τ • (cutCoord χ 1 ∘ S) at h
  rw [h, fderiv_const_smul ((hs.differentiable (by simp) (S z)).comp z S.differentiableAt),
    fderiv_comp z (hs.differentiable (by simp) _) S.differentiableAt,
    S.fderiv, norm_smul, Real.norm_of_nonneg hτ.le]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hτ.le).trans ?_
  have hS : ‖S‖ ≤ τ⁻¹ := by
    simp only [S, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hτ.le)]
    simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
      (E := Amb d)) (inv_nonneg.mpr hτ.le)
  calc
    _ ≤ τ * (max 1 C * τ⁻¹) := by
      gcongr
      exact (hC _).trans (le_max_right _ _)
    _ = _ := by rw [mul_left_comm τ, mul_inv_cancel₀ hτ.ne', mul_one]

variable {g : Grid} {d : ℕ} {T : Config g.X (d+1)}

@[expose] def tangentCut (χ : PassProfile (1/32) (1/16)) (τ : ℝ)
    (T : Config g.X (d+1)) (z : TangentCoords T) : TangentCoords T :=
  fun x => χ.f (‖z x‖ / τ) • z x

theorem tangentCut_eq (χ : PassProfile (1/32) (1/16)) (τ : ℝ)
    {E : Frame d g.X} (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (z : TangentCoords T) (x : g.X) :
    tangentCut χ τ T z x = tangentFrame E hE x
      (cutCoord χ τ ((tangentFrame E hE x).symm (z x))) := by
  rw [tangentCut, cutCoord, LinearIsometryEquiv.norm_map, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

theorem tangentCut_norm (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ)
    {E : Frame d g.X} (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (z : TangentCoords T) (x : g.X) :
    ‖tangentCut χ τ T z x‖ ≤ τ/16 ∧ ‖tangentCut χ τ T z x‖ ≤ ‖z x‖ := by
  constructor
  · rw [tangentCut_eq χ τ hE, LinearIsometryEquiv.norm_map]
    exact cutCoord_bound χ hτ _
  · rw [tangentCut, norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2

theorem tangentCut_derivative {χ : PassProfile (1/32) (1/16)} {τ C : ℝ}
    (hτ : 0 < τ) (hcut : ∀ z : Amb d, ‖fderiv ℝ (cutCoord χ τ) z‖ ≤ C)
    {E : Frame d g.X} (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (z : TangentCoords T) :
    DifferentiableAt ℝ (tangentCut χ τ T) z ∧
      ∀ v x, ‖fderiv ℝ (tangentCut χ τ T) z v x‖ ≤ C*‖v x‖ := by
  let L (x : g.X) := tangentFrame E hE x
  let J (x : g.X) : TangentCoords T →L[ℝ] Bg.SpinTangent (T x) := proj x
  let I (x : g.X) := (L x).symm.toLinearIsometry.toContinuousLinearMap
  let O (x : g.X) := (L x).toLinearIsometry.toContinuousLinearMap
  let D (x : g.X) := fderiv ℝ (cutCoord χ τ) (I x (z x))
  let G (x : g.X) := O x ∘SL D x ∘SL I x ∘SL J x
  have hG (x : g.X) : HasFDerivAt (fun z => tangentCut χ τ T z x) (G x) z := by
    have hinner : HasFDerivAt (fun z => I x (z x)) (I x ∘SL J x) z :=
      ((I x).comp (J x)).hasFDerivAt
    have hcut' : HasFDerivAt (cutCoord χ τ) (D x) (I x (z x)) :=
      ((cutCoord_smooth χ hτ).differentiable (by simp) _).hasFDerivAt
    have houter : HasFDerivAt (O x) (O x) (cutCoord χ τ (I x (z x))) := (O x).hasFDerivAt
    have he : (fun z => tangentCut χ τ T z x) =
      fun z => O x (cutCoord χ τ (I x (z x))) :=
      funext fun v => tangentCut_eq χ τ hE v x
    rw [he]
    have hh := hcut'.comp z hinner
    exact houter.comp z hh
  have h : HasFDerivAt (tangentCut χ τ T) (ContinuousLinearMap.pi G) z :=
    hasFDerivAt_pi.mpr hG
  refine ⟨h.differentiableAt, ?_⟩
  intro v x
  rw [h.fderiv]
  change ‖L x (D x (I x (v x)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have hnorm : ‖I x (v x)‖ = ‖v x‖ := (L x).symm.norm_map _
  exact ((D x).le_opNorm _).trans (by rw [hnorm]; gcongr; exact hcut _)


theorem cutoff_decomposition {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} (hE : Stiff.IsFrame (fun x => (T x : Amb (d+1))) E)
    (hT : ∀ x, D.pred V x = (T x : Amb (d+1))) (z : TangentCoords T) :
    D.W V E ((chartEquiv E hE).symm z) =
      g.W D.φ D.b D.incoming.U V (tangentCut D.trunc D.tests.τ T z) +
        D.quad E (euclidSite ((chartEquiv E hE).symm z)) -
        D.quad E (fun x => cutCoord D.trunc D.tests.τ
          (euclidSite ((chartEquiv E hE).symm z) x)) := by
  let L := chartEquiv E hE
  have h (x : g.X) : tangentFrame E hE x (euclidSite (L.symm z) x) = z x := by
    rw [← chartEquiv_apply]
    exact congrFun (L.apply_symm_apply z) x
  have hc (x : g.X) : tangentFrame E hE x (cutCoord D.trunc D.tests.τ
      (euclidSite (L.symm z) x)) = tangentCut D.trunc D.tests.τ T z x := by
    rw [cutCoord, map_smul, ← (tangentFrame E hE x).norm_map, h, tangentCut]
  have hq : D.q V E (L.symm z) = movingChart (tangentCut D.trunc D.tests.τ T z) := by
    funext x
    rw [ConditionalData.q, spinAt, hT, movingChart, Bg.spinGraphChart, ← hc,
      tangentFrame_apply, LinearIsometryEquiv.norm_map]
  change D.W V E (L.symm z) = _
  rw [ConditionalData.W, hq, Grid.W]
  simp only [← hc, LinearIsometryEquiv.norm_map]
  ring

end

end SigmaModel.ConditionalLocalMinimum

