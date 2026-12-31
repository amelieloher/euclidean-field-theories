module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Density
public import SigmaModel.Proofs.Bg.Sphere.Zonal.Integral
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Words
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Zonal smoothing commutes with rotation derivatives (L3280). -/

public section

open MeasureTheory NormedSpace
open scoped BigOperators

namespace SigmaModel.Bg
namespace Zonal

noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ}

private def flow (x : ι) (A : Amb n →L[ℝ] Amb n) (t : ℝ) (v : ι → Amb n) :
    ι → Amb n :=
  Function.update v x (exp (t • A) (v x))

omit [Fintype ι] in
private theorem flow_zero (x : ι) (A : Amb n →L[ℝ] Amb n) (v : ι → Amb n) :
    flow x A 0 v = v := by
  simp [flow, rotationExp_zero]

private theorem hasDerivAt_flow (x : ι) (A : Amb n →L[ℝ] Amb n)
    (v : ι → Amb n) (t : ℝ) :
    HasDerivAt (fun s => flow x A s v) (siteGenerator x A (flow x A t v)) t := by
  apply hasDerivAt_pi.mpr
  intro y
  by_cases h : y = x
  · subst y
    simpa [flow, siteGenerator] using hasDerivAt_rotationExp_apply A t (v x)
  · simpa [flow, siteGenerator, Function.update_of_ne h, Pi.single_eq_of_ne h] using
      hasDerivAt_const t (v y)

omit [Fintype ι] in
private theorem continuous_flow (x : ι) (A : Amb n →L[ℝ] Amb n) :
    Continuous (fun p : ℝ × (ι → Amb n) => flow x A p.1 p.2) := by
  apply continuous_pi
  intro y
  by_cases h : y = x
  · subst y
    simp only [flow, Function.update_self]
    have he : Continuous (exp : (Amb n →L[ℝ] Amb n) → Amb n →L[ℝ] Amb n) :=
      continuous_iff_continuousAt.mpr fun B => (exp_analytic (𝕂 := ℝ) B).continuousAt
    exact (he.comp (continuous_fst.smul continuous_const)).clm_apply
      ((continuous_apply x).comp continuous_snd)
  · simpa [flow, Function.update_of_ne h, Function.comp_def] using
      (continuous_apply y).comp continuous_snd

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_ambient :
    Continuous (ambientConfig : Config ι n → ι → Amb n) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

omit [DecidableEq ι] in
private theorem continuous_weight (ε : ℝ) (q : Config ι n) :
    Continuous (fun v : Config ι n => ∏ i, zonalDensity ε (q i) (v i)) :=
  continuous_finsetProd _ fun i _ => (continuous_density ε (q i)).comp (continuous_apply i)

private def flowIso (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (t : ℝ)
    (i : ι) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  if i = x then rotationExpIso A hA t else LinearIsometryEquiv.refl ℝ _

omit [Fintype ι] in
private theorem ambient_siteRot (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (t : ℝ) (q : Config ι n) :
    ambientConfig (siteRot (flowIso x A hA t) q) = flow x A t (ambientConfig q) := by
  funext i
  by_cases h : i = x
  · subst i
    simp only [ambientConfig, siteRot, flowIso, ite_true, flow, Function.update_self]
    rfl
  · simp [ambientConfig, siteRot, flowIso, rotSpin, flow, h]

omit [DecidableEq ι] [CompleteSpace E] in
private theorem average_covariant (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (g : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (F : Config ι n → E) (hF : Continuous F)
    (q : Config ι n) :
    zonalAverage ε F (siteRot g q) = zonalAverage ε (F ∘ siteRot g) q := by
  have hm := ProductRotation.proof n g
  let f := fun v : Config ι n => (∏ i, zonalDensity ε (siteRot g q i) (v i)) • F v
  have hf : Continuous f := (continuous_weight ε (siteRot g q)).smul hF
  have hmap := integral_map (μ := productUnif ι n) (φ := siteRot g) (f := f)
    hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at hmap
  change (∫ v, f v ∂productUnif ι n) = _
  rw [hmap]
  unfold zonalAverage
  apply integral_congr_ae
  filter_upwards [] with v
  apply congrArg (fun r : ℝ => r • F (siteRot g v))
  apply Finset.prod_congr rfl
  intro i _
  change zonalDensity ε (rotSpin (g i) (q i)) (rotSpin (g i) (v i)) = zonalDensity ε (q i) (v i)
  exact ((ZonalDensity.proof n hn ε hε hε' (q i)).2.2.2 (v i)).2.2.2 (g i)

private theorem hasDerivAt_average_flow (ε : ℝ) (x : ι) (A : Amb n →L[ℝ] Amb n)
    (F : (ι → Amb n) → E) (hF : ContDiff ℝ 1 F) (q : Config ι n) :
    HasDerivAt (fun t => zonalAverage ε (fun v => F (flow x A t (ambientConfig v))) q)
      (zonalAverage ε (rotDeriv x A F ∘ ambientConfig) q) 0 := by
  have : IsFiniteMeasure (productUnif ι n) := by
    have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
    unfold productUnif
    infer_instance
  let K := fun v : Config ι n => ∏ i, zonalDensity ε (q i) (v i)
  let U := fun p : ℝ × Config ι n => flow x A p.1 (ambientConfig p.2)
  have hU : Continuous U :=
    (continuous_flow x A).comp (continuous_fst.prodMk (continuous_ambient.comp continuous_snd))
  let D := fun p : ℝ × Config ι n => K p.2 • rotDeriv x A F (U p)
  have hc : Continuous D := (continuous_weight ε q).comp continuous_snd |>.smul
    (((hF.continuous_fderiv (by decide)).clm_apply (siteGenerator x A).continuous).comp hU)
  let L := fun t v => (1 : ℝ →L[ℝ] ℝ).smulRight (D (t, v))
  have hL : Continuous (fun p : ℝ × Config ι n => L p.1 p.2) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E) 1).continuous.comp hc
  have hH (t : ℝ) : Continuous (fun v => K v • F (U (t, v))) :=
    (continuous_weight ε q).smul (hF.continuous.comp (hU.comp
      (continuous_const.prodMk continuous_id)))
  have hd (t : ℝ) (v : Config ι n) :
      HasFDerivAt (fun s => K v • F (U (s, v))) (L t v) t := by
    have hF' := (hF.differentiable (by decide) (U (t, v))).hasFDerivAt
    have h := (hF'.comp_hasDerivAt t (hasDerivAt_flow x A (ambientConfig v) t)).const_smul (K v)
    have h' := h.hasFDerivAt
    change HasFDerivAt (fun s => K v • F (U (s, v)))
      (ContinuousLinearMap.toSpanSingleton ℝ (D (t, v))) t at h'
    exact h'
  have hi := hasFDerivAt_compactIntegral
    (μ := productUnif ι n) (fun t => (hH t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun t => (hL.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hd (fun p => ‖L p.1 p.2‖) hL.norm (fun _ _ => le_rfl) 0
  have hInt : Integrable (L 0) (productUnif ι n) :=
    (hL.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heval := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.apply ℝ E (1 : ℝ)) hInt
  change (∫ v, L 0 v 1 ∂productUnif ι n) = (∫ v, L 0 v ∂productUnif ι n) 1 at heval
  have hi' := hi.hasDerivAt
  change HasDerivAt _ ((∫ v, L 0 v ∂productUnif ι n) 1) 0 at hi'
  rw [← heval] at hi'
  simpa [zonalAverage, U, K, L, D, flow_zero, Function.comp_apply] using hi'

private theorem rotDeriv_average (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (F G : (ι → Amb n) → E) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hFG : ∀ q, G (ambientConfig q) = zonalAverage ε (F ∘ ambientConfig) q)
    (q : Config ι n) :
    rotDeriv x A G (ambientConfig q) = zonalAverage ε (rotDeriv x A F ∘ ambientConfig) q := by
  have hcurve : ∀ t, G (flow x A t (ambientConfig q)) =
      zonalAverage ε (fun v => F (flow x A t (ambientConfig v))) q := by
    intro t
    rw [← ambient_siteRot x A hA, hFG, average_covariant hn hε hε' _ _
      (hF.continuous.comp continuous_ambient)]
    simp only [Function.comp_def, ambient_siteRot]
  have hG' := (hG.differentiable (by decide) (flow x A 0 (ambientConfig q))).hasFDerivAt
  have h := hG'.comp_hasDerivAt 0 (hasDerivAt_flow x A (ambientConfig q) 0)
  rw [flow_zero] at h
  have hh := hasDerivAt_average_flow ε x A F hF q
  rw [← funext hcurve] at hh
  exact h.unique hh

end

end Zonal

open Zonal

theorem ZonalSmoothingCommutes.proof : ZonalSmoothingCommutes.Stmt := by
  intro n hn ι E _ _ _ _ _ ε k F G hε hε' hF hG hFG w
  induction w with
  | nil => exact fun _ _ => hFG
  | cons a w ih =>
    intro hw hskew q
    have hw' : 1 + w.length ≤ k := by simpa [Nat.add_comm] using hw
    have hs := fun b hb => hskew b (List.mem_cons_of_mem a hb)
    have hFw := RotationWords.contDiff_rotWord w F 1 (hF.of_le (by exact_mod_cast hw'))
    have hGw := RotationWords.contDiff_rotWord w G 1 (hG.of_le (by exact_mod_cast hw'))
    exact rotDeriv_average hn hε hε' a.1 a.2 (hskew a (by simp)) _ _ hFw hGw
      (ih (by omega) hs) q

end SigmaModel.Bg



