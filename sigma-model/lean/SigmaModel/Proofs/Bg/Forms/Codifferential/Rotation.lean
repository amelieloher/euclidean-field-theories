module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Integration by parts in the projected coordinate frame for `SmoothFormCodiff`
(L229, L5731–L5735).
-/

public section

open MeasureTheory

namespace SigmaModel.Bg.Codifferential

open FormCalc

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {n : ℕ}

/-- Directional differentiation along a projected coordinate vector. -/
@[expose] noncomputable def frameDeriv (F : (ι → Amb n) → 𝕜) (q : Config ι n)
    (b : ι × Fin n) : 𝕜 :=
  fderiv ℝ F (ambient q) (frame q b)

omit [Fintype ι] in
theorem continuous_ambient : Continuous (ambient : Config ι n → ι → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

theorem continuous_frameDeriv {F : (ι → Amb n) → 𝕜}
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (b : ι × Fin n) :
    Continuous (fun q => frameDeriv F q b) :=
  (((hF.fderiv_right (by simp)).clm_apply (smooth_ambFrame b)).continuous).comp continuous_ambient

private theorem finite_area : IsFiniteMeasure (productUnif ι n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  unfold productUnif
  infer_instance

/-- An exponential law with continuous potential on the compact configuration space is finite. -/
theorem finite_expLaw {U : (ι → Amb n) → ℝ} (hU : Continuous U) :
    IsFiniteMeasure (expLaw U) := by
  let := finite_area (ι := ι) (n := n)
  have hc : Continuous fun q : Config ι n => Real.exp (-U (ambient q)) :=
    Real.continuous_exp.comp (hU.comp continuous_ambient).neg
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨?_⟩
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal C) fun q => ?_) ?_
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC q (Set.mem_univ q)))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem integral_expLaw {U : (ι → Amb n) → ℝ} (hU : Continuous U)
    (F : Config ι n → 𝕜) :
    (∫ q, F q ∂expLaw U) =
      ∫ q, Real.exp (-U (ambient q)) • F q ∂productUnif ι n := by
  have hm : Measurable (fun q : Config ι n => ENNReal.ofReal (Real.exp (-U (ambient q)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      (hU.comp continuous_ambient).neg).measurable
  rw [expLaw, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

open Classical in
private theorem sum_rotDeriv_coord (q : Config ι n) (x : ι) (i : Fin n) :
    ∑ j, rotDeriv x (coordinateRotation i j) (coord x j) (ambient q) =
      (1 - (n : ℝ)) * (q x : Amb n) i := by
  simp only [rotDeriv, ContinuousLinearMap.fderiv, siteGenerator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Pi.single_eq_same,
    coord_apply, ambient, coordinateRotation_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp [basisVec, Finset.sum_sub_distrib, mul_ite, sub_mul]

open Classical in
private theorem sum_rotDeriv_frame (q : Config ι n) (x : ι) (i : Fin n)
    (F : (ι → Amb n) → 𝕜) :
    ∑ j, (q x : Amb n) j • rotDeriv x (coordinateRotation i j) F (ambient q) =
      frameDeriv F q (x, i) := by
  rw [frameDeriv, frame_rotation, map_sum]
  simp only [map_smul, rotDeriv]

/-- Integration by parts along a frame vector with its sphere divergence. -/
theorem frame_ibp {U : (ι → Amb n) → ℝ} {H : (ι → Amb n) → 𝕜}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H)
    (x : ι) (i : Fin n) :
    (∫ q, frameDeriv H q (x, i) ∂expLaw U) =
      ∫ q, (frameDeriv U q (x, i) + ((n : ℝ) - 1) * (q x : Amb n) i) •
        H (ambient q) ∂expLaw U := by
  classical
  let := finite_area (ι := ι) (n := n)
  have h1 : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by simp
  let L (j : Fin n) (q : Config ι n) :=
    (Real.exp (-U (ambient q)) * coord x j (ambient q)) •
      rotDeriv x (coordinateRotation i j) H (ambient q)
  let R (j : Fin n) (q : Config ι n) :=
    (Real.exp (-U (ambient q)) *
      (coord x j (ambient q) * rotDeriv x (coordinateRotation i j) U (ambient q) -
        rotDeriv x (coordinateRotation i j) (coord x j) (ambient q))) • H (ambient q)
  have ha (q : Config ι n) : ambientConfig q = ambient q := rfl
  have hIBP (j : Fin n) := RotationIBP.proof n x (coordinateRotation i j) H U (coord x j)
    (fun _ => 1) (coordinateRotation_skew i j) (hH.of_le h1) (hU.of_le h1)
    (coord x j).contDiff (integrable_const _) (fun _ _ _ => rfl)
  have hj (j : Fin n) :
      Integrable (L j) (productUnif ι n) ∧ Integrable (R j) (productUnif ι n) ∧
        (∫ q, L j q ∂productUnif ι n) = ∫ q, R j q ∂productUnif ι n := by
    simpa only [L, R, one_mul, ha] using hIBP j
  simp only [integral_expLaw hU.continuous]
  have hL (q : Config ι n) : ∑ j, L j q =
      Real.exp (-U (ambient q)) • frameDeriv H q (x, i) := by
    simp only [L, mul_smul, ← Finset.smul_sum, coord_apply, ambient]
    exact congrArg (Real.exp (-U (ambient q)) • ·) (sum_rotDeriv_frame q x i H)
  have hR (q : Config ι n) : ∑ j, R j q =
      Real.exp (-U (ambient q)) •
        ((frameDeriv U q (x, i) + ((n : ℝ) - 1) * (q x : Amb n) i) • H (ambient q)) := by
    simp only [R, ← Finset.sum_smul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      coord_apply, ambient]
    have hh := sum_rotDeriv_frame q x i U
    simp only [smul_eq_mul] at hh
    rw [hh, sum_rotDeriv_coord, ← mul_smul]
    congr 1
    ring
  simp_rw [← hL, ← hR]
  rw [integral_finsetSum _ (fun j _ => (hj j).1),
    integral_finsetSum _ (fun j _ => (hj j).2.1)]
  exact Finset.sum_congr rfl fun j _ => (hj j).2.2

end SigmaModel.Bg.Codifferential




