module

public import SigmaModel.Proofs.Prob.ChartJacobian.BlockDet
public import SigmaModel.Proofs.Prob.ChartJacobian.Frames
public import SigmaModel.Proofs.Prob.ChartJacobian.Differential

/-!
Proof of ProbSphereChartJacobian (P2:L1840–1845, P1:L3866–3879).
Adjoining the unit normals to the chart derivative gives two block-triangular
determinants. Their normal coordinate factors are the hemisphere heights.
-/

public section

namespace SigmaModel.ProbChart

open Bg LinearMap Filter

noncomputable section

variable {I : Type*} [Fintype I] {n : ℕ}

private abbrev V (I : Type*) (n : ℕ) := I → Amb n
private abbrev E (I : Type*) (n : ℕ) := I → Amb (n-1)
private abbrev N (I : Type*) := I → ℝ
private abbrev W (I : Type*) (n : ℕ) := E I n × N I

private def normalRead (q : Config I n) : V I n →ₗ[ℝ] N I :=
  LinearMap.pi fun i => (innerSL ℝ (q i : Amb n)).toLinearMap.comp (LinearMap.proj i)

private def normalLift (q : Config I n) : N I →ₗ[ℝ] V I n :=
  LinearMap.pi fun i => (LinearMap.id.smulRight (q i : Amb n)).comp (LinearMap.proj i)

omit [Fintype I] in
private theorem normalRead_apply (q : Config I n) (v : V I n) (i : I) :
    normalRead q v i = inner ℝ (q i : Amb n) (v i) := rfl

omit [Fintype I] in
private theorem normalLift_apply (q : Config I n) (t : N I) (i : I) :
    normalLift q t i = t i • (q i : Amb n) := rfl

omit [Fintype I] in
private theorem normal_inverse (q : Config I n) (t : N I) :
    normalRead q (normalLift q t) = t := by
  funext i
  simp [normalRead_apply, normalLift_apply, real_inner_smul_right]

private def tilted (a q : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) : V I n →ₗ[ℝ] W I n :=
  (coords a e).toLinearMap.prod (normalRead q)

omit [Fintype I] in
private theorem frame_coord (a : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) (v : V I n) :
    (fieldFrame a e v).1 = coords a e v := by
  funext i
  simp only [fieldFrame_apply, siteFrame_apply, coords_apply]

private theorem tilted_det (a q : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) :
    LinearMap.det ((tilted a q e).comp (fieldFrame a e).symm.toLinearMap) =
      ∏ i, inner ℝ (a i : Amb n) (q i : Amb n) := by
  let C := LinearMap.pi fun i =>
    ((inner ℝ (a i : Amb n) (q i : Amb n)) •
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp (LinearMap.proj i)
  have h₁ (p : W I n) :
      (tilted a q e ((fieldFrame a e).symm p)).1 = p.1 := by
    change coords a e ((fieldFrame a e).symm p) = _
    rw [← frame_coord, LinearEquiv.apply_symm_apply]
  have h₂ (t : N I) : (tilted a q e ((fieldFrame a e).symm (0, t))).2 = C t := by
    funext i
    change normalRead q ((fieldFrame a e).symm (0, t)) i = C t i
    rw [normalRead_apply, fieldFrame_symm_apply, siteFrame_symm_apply]
    simp [C, real_inner_comm (q i : Amb n) (a i : Amb n), real_inner_smul_right, mul_comm]
  rw [det_block_lower _ LinearMap.id C h₁ h₂, LinearMap.det_id, one_mul]
  rw [LinearMap.det_pi]
  simp

private def extended (q r : Config I n) (L : V I n →L[ℝ] V I n) : V I n →ₗ[ℝ] V I n :=
  L.toLinearMap.comp (LinearMap.id - (normalLift q).comp (normalRead q)) +
    (normalLift r).comp (normalRead q)

private theorem extended_det (q r : Config I n) (L : V I n →L[ℝ] V I n) :
    probExtendedJacobian (ambientConfig q) (ambientConfig r) L =
      |LinearMap.det (extended q r L)| := by
  unfold probExtendedJacobian
  apply congrArg abs
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro v
  simp only [extended, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, ContinuousLinearMap.coe_coe]
  congr 1

private def augmented (q : Config I n) (D : E I n →L[ℝ] V I n) : W I n →ₗ[ℝ] V I n :=
  D.toLinearMap.comp (LinearMap.fst ℝ _ _) + (normalLift q).comp (LinearMap.snd ℝ _ _)

omit [Fintype I] in
private theorem augmented_apply (q : Config I n) (D : E I n →L[ℝ] V I n) (p : W I n) :
    augmented q D p = D p.1 + normalLift q p.2 := rfl

private theorem augmented_det (a q : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) (D : E I n →L[ℝ] V I n)
    (hD : ∀ w, coords a e (D w) = w) (hq : ∀ w, normalRead q (D w) = 0) :
    LinearMap.det ((tilted a q e).comp (augmented q D)) = 1 := by
  have h₁ (w : E I n) : (tilted a q e (augmented q D (w, 0))).1 = w := by
    simp [tilted, augmented_apply, hD]
  have h₂ (p : W I n) : (tilted a q e (augmented q D p)).2 = p.2 := by
    simp [tilted, augmented_apply, hq, normal_inverse]
  rw [det_block_upper ((tilted a q e).comp (augmented q D)) LinearMap.id
    LinearMap.id h₁ h₂, LinearMap.det_id, LinearMap.det_id, mul_one]

omit [Fintype I] in
private theorem extended_augmented (q r : Config I n) (L : V I n →L[ℝ] V I n)
    (D : E I n →L[ℝ] V I n) (hq : ∀ w, normalRead q (D w) = 0)
    (p : W I n) :
    extended q r L (augmented q D p) = L (D p.1) + normalLift r p.2 := by
  have hh : normalRead q (augmented q D p) = p.2 := by
    rw [augmented_apply, map_add, hq, normal_inverse, zero_add]
  simp only [extended, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, ContinuousLinearMap.coe_coe]
  rw [hh, augmented_apply, add_sub_cancel_right]

private theorem mapped_augmented_det (b q r : Config I n)
    (e' : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (b i))
    (L : V I n →L[ℝ] V I n) (D : E I n →L[ℝ] V I n)
    (hq : ∀ w, normalRead q (D w) = 0) (hr : ∀ w, normalRead r (L (D w)) = 0) :
    LinearMap.det ((tilted b r e').comp ((extended q r L).comp (augmented q D))) =
      LinearMap.det ((coords b e').comp (L.comp D)).toLinearMap := by
  have h₁ (w : E I n) :
      (tilted b r e' (extended q r L (augmented q D (w, 0)))).1 =
        coords b e' (L (D w)) := by
    rw [extended_augmented q r L D hq]
    simp [tilted]
  have h₂ (p : W I n) :
      (tilted b r e' (extended q r L (augmented q D p))).2 = p.2 := by
    rw [extended_augmented q r L D hq]
    simp [tilted, hr, normal_inverse]
  rw [det_block_upper _ ((coords b e').comp (L.comp D)).toLinearMap LinearMap.id h₁ h₂,
    LinearMap.det_id, mul_one]

private theorem chart_height (a : Sph n) (e : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent a)
    (z : Amb (n-1)) :
    inner ℝ (a : Amb n) (spinGraphChart a (e z)) = Real.sqrt (1 - ‖z‖ ^ 2) := by
  simp [spinGraphChart, inner_add_right, real_inner_smul_right, normal_tangent]

private theorem positive_height (a q : Sph n)
    (e : Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent a)
    (h : 0 < inner ℝ (a : Amb n) (q : Amb n)) :
    inner ℝ (a : Amb n) (q : Amb n) =
      Real.sqrt (1 - ‖e.symm ((SpinTangent a).orthogonalProjectionOnto q)‖ ^ 2) := by
  have hn := siteFrame_symm_norm_sq a e (siteFrame a e q)
  rw [LinearEquiv.symm_apply_apply, siteFrame_apply] at hn
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  rw [hq] at hn
  have hh : 1 - ‖e.symm ((SpinTangent a).orthogonalProjectionOnto q)‖ ^ 2 =
      inner ℝ (a : Amb n) (q : Amb n) ^ 2 := by
    linarith
  rw [hh, Real.sqrt_sq h.le]

private theorem image_near_unit (a : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i)) (z : E I n)
    (hz : ∀ i, ‖z i‖ < 1) (T : Config I n → Config I n) (F : V I n → V I n)
    (hF : ∀ q, F (ambientConfig q) = ambientConfig (T q)) :
    ∀ᶠ w in nhds z, ∀ i, ‖F (chart a e w) i‖ = 1 := by
  filter_upwards [chart_near_unit a e z hz] with w hw i
  let s : Config I n := fun j => ⟨chart a e w j, by simpa [Metric.mem_sphere] using hw j⟩
  have hs : ambientConfig s = chart a e w := by rfl
  rw [← hs, hF]
  simp [ambientConfig]

private theorem chart_ratio (a b : Config I n)
    (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (a i))
    (e' : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] SpinTangent (b i))
    (T : Config I n → Config I n) (F : V I n → V I n)
    (q : Config I n) (z : E I n) (hz : ∀ i, ‖z i‖ < 1)
    (hq : ambientConfig q = chart a e z)
    (hF : ∀ q, F (ambientConfig q) = ambientConfig (T q))
    (hdF : DifferentiableAt ℝ F (ambientConfig q))
    (hb : ∀ i, 0 < inner ℝ (b i : Amb n) (T q i : Amb n)) :
    |LinearMap.det (fderiv ℝ (fun w => coords b e' (F (chart a e w))) z).toLinearMap| *
        (∏ i, Real.sqrt (1 - ‖z i‖ ^ 2)) =
      probSphereJacobian T F q *
        ∏ i, Real.sqrt (1 - ‖coords b e' (F (chart a e z)) i‖ ^ 2) := by
  let r := T q
  let D := fderiv ℝ (chart a e) z
  let L := fderiv ℝ F (ambientConfig q)
  have hchart : HasFDerivAt (chart a e) D z :=
    (chart_differentiableAt a e z hz).hasFDerivAt
  have hL : HasFDerivAt F L (chart a e z) := by
    rw [← hq]
    exact hdF.hasFDerivAt
  have hr : F (chart a e z) = ambientConfig r := by
    rw [← hq, hF]
  have hmap := hL.comp z hchart
  have hcoor : fderiv ℝ (fun w => coords b e' (F (chart a e w))) z =
      (coords b e').comp (L.comp D) := ((coords b e').hasFDerivAt.comp z hmap).fderiv
  have hD (w : E I n) : coords a e (D w) = w := by
    have h := congrArg (fun M : E I n →L[ℝ] E I n => M w)
      (chart_deriv_coords a e z hz)
    simpa [D] using h
  have hqD (w : E I n) : normalRead q (D w) = 0 := by
    funext i
    rw [normalRead_apply]
    have h := tangent_of_near_unit (chart a e) z D hchart (chart_near_unit a e z hz) w i
    rw [← hq] at h
    exact h
  have hrD (w : E I n) : normalRead r (L (D w)) = 0 := by
    funext i
    rw [normalRead_apply]
    have h := tangent_of_near_unit (F ∘ chart a e) z (L.comp D) hmap
      (image_near_unit a e z hz T F hF) w i
    simpa only [Function.comp_apply, hr, ambientConfig, ContinuousLinearMap.comp_apply,
      Pi.zero_apply] using h
  have h := abs_det_ratio (fieldFrame a e) (fieldFrame b e') (tilted a q e)
    (tilted b r e') (augmented q D) (extended q r L) (fieldFrame_abs_det b a e' e)
  rw [mapped_augmented_det b q r e' L D hqD hrD, tilted_det, tilted_det,
    augmented_det a q e D hD hqD, abs_one, mul_one] at h
  have haheight (i : I) : inner ℝ (a i : Amb n) (q i : Amb n) =
      Real.sqrt (1 - ‖z i‖ ^ 2) := by
    have hi := congrFun hq i
    change (q i : Amb n) = spinGraphChart (a i) (e i (z i)) at hi
    rw [hi, chart_height]
  have hbheight (i : I) : inner ℝ (b i : Amb n) (r i : Amb n) =
      Real.sqrt (1 - ‖coords b e' (F (chart a e z)) i‖ ^ 2) := by
    rw [hr, coords_apply]
    exact positive_height (b i) (r i) (e' i) (hb i)
  simp_rw [haheight, hbheight] at h
  have haProd : 0 ≤ ∏ i, Real.sqrt (1 - ‖z i‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hbProd : 0 ≤ ∏ i, Real.sqrt (1 - ‖coords b e' (F (chart a e z)) i‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [abs_of_nonneg haProd, abs_of_nonneg hbProd] at h
  rw [hcoor, probSphereJacobian, extended_det]
  exact h

end

end SigmaModel.ProbChart

namespace SigmaModel

theorem ProbSphereChartJacobian.proof : ProbSphereChartJacobian.Stmt := by
  intro I _ n _ a b e e' T F hdF hF q z hz hq hb
  exact ProbChart.chart_ratio a b e e' T F q z hz hq hF
    ((hdF q).differentiableAt (by simp)) hb

end SigmaModel
