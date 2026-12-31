module

public import Phi44.Proofs.S7b.Calc.Parameter
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Regularity of exponentially tilted moments, used for the coarse-field
cumulants in paper lines 1460–1463 and 1944–1946. -/

open MeasureTheory Filter Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {X J : Type} [Fintype X] [Fintype J]

private theorem tiltGrowth_linear {A : (X → ℝ) → (J → ℝ) →L[ℝ] ℝ}
    (hA : Continuous A) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    (v : J → ℝ) : HasExpGrowth (fun x => A x v) := by
  refine ⟨hA.clm_apply continuous_const, C * ‖v‖, 1, fun x => ?_⟩
  rw [← Real.norm_eq_abs, one_mul]
  calc
    ‖A x v‖ ≤ ‖A x‖ * ‖v‖ := (A x).le_opNorm v
    _ ≤ (C * ‖x‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    _ = (C * ‖v‖) * ‖x‖ := by ring
    _ ≤ (C * ‖v‖) * Real.exp ‖x‖ := by
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp ‖x‖]) (by positivity)

private noncomputable def tiltedRaw (μ : Measure (X → ℝ)) (A : (X → ℝ) → (J → ℝ) →L[ℝ] ℝ)
    (F : (X → ℝ) → ℝ) (z : J → ℝ) : ℝ :=
  ∫ x, Real.exp (A x z) * F x ∂μ

private theorem tiltedRaw_deriv {μ : Measure (X → ℝ)}
    (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {A : (X → ℝ) → (J → ℝ) →L[ℝ] ℝ} (hA : Continuous A)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    {F : (X → ℝ) → ℝ} (hF : HasExpGrowth F) (z : J → ℝ) :
    HasFDerivAt (tiltedRaw μ A F)
      (∫ x, (Real.exp (A x z) * F x) • A x ∂μ) z ∧
    Integrable (fun x => (Real.exp (A x z) * F x) • A x) μ := by
  obtain ⟨hFc, K, a, hK⟩ := hF
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg (F 0)).trans (hK 0)
  let D := fun (w : J → ℝ) (x : X → ℝ) => (Real.exp (A x w) * F x) • A x
  let B := C * (‖z‖ + 1) + a
  have hD (x : X → ℝ) (w : J → ℝ) : HasFDerivAt (fun v => Real.exp (A x v) * F x) (D w x) w := by
    simpa only [D, smul_smul, mul_comm] using (((A x).hasFDerivAt (x := w)).exp).mul_const (F x)
  have hcA (w : J → ℝ) : Continuous (fun x => A x w) := hA.clm_apply continuous_const
  have hcont (w : J → ℝ) : Continuous (D w) :=
    (((Real.continuous_exp.comp (hcA w))).mul hFc).smul hA
  have hExp (w : J → ℝ) (hw : w ∈ Metric.ball z 1) (x : X → ℝ) :
      Real.exp (A x w) ≤ Real.exp (C * (‖z‖ + 1) * ‖x‖) := by
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hh := norm_add_le (w - z) z
      rw [sub_add_cancel] at hh
      linarith only [hw, hh]
    have h := (A x).le_opNorm w
    rw [Real.norm_eq_abs] at h
    apply Real.exp_le_exp.mpr
    calc
      A x w ≤ ‖A x‖ * ‖w‖ := (le_abs_self _).trans h
      _ ≤ C * ‖x‖ * (‖z‖ + 1) :=
        mul_le_mul (hbound x) hw' (norm_nonneg _) (by positivity)
      _ = C * (‖z‖ + 1) * ‖x‖ := by ring
  have hPre (w : J → ℝ) (hw : w ∈ Metric.ball z 1) (x : X → ℝ) :
      ‖Real.exp (A x w) * F x‖ ≤ K * Real.exp (B * ‖x‖) := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    calc
      _ ≤ Real.exp (C * (‖z‖ + 1) * ‖x‖) * (K * Real.exp (a * ‖x‖)) :=
        mul_le_mul (hExp w hw x) (hK x) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by dsimp [B]; rw [add_mul, Real.exp_add]; ring
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self zero_lt_one
  have hRaw : Integrable (fun x => Real.exp (A x z) * F x) μ :=
    ((hm B).const_mul K).mono' (((Real.continuous_exp.comp (hcA z)).mul hFc).aestronglyMeasurable)
      (Eventually.of_forall (hPre z hz))
  have hBound (x : X → ℝ) (w : J → ℝ) (hw : w ∈ Metric.ball z 1) :
      ‖D w x‖ ≤ (K * C) * Real.exp ((B + 1) * ‖x‖) := by
    change ‖(Real.exp (A x w) * F x) • A x‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ (K * Real.exp (B * ‖x‖)) * (C * ‖x‖) :=
        mul_le_mul (hPre w hw x) (hbound x) (norm_nonneg _) (by positivity)
      _ = (K * C) * Real.exp (B * ‖x‖) * ‖x‖ := by ring
      _ ≤ _ := by
        rw [show (B + 1) * ‖x‖ = B * ‖x‖ + ‖x‖ by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp ‖x‖]) (by positivity)
  have hDom := (hm (B + 1)).const_mul (K * C)
  exact ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => ((Real.continuous_exp.comp (hcA w)).mul hFc).aestronglyMeasurable)
    hRaw (hcont z).aestronglyMeasurable (Eventually.of_forall hBound)
    hDom (Eventually.of_forall fun x w _ => hD x w),
    hDom.mono' (hcont z).aestronglyMeasurable (Eventually.of_forall fun x => hBound x z hz)⟩

private theorem tiltedRaw_smooth {μ : Measure (X → ℝ)}
    (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {A : (X → ℝ) → (J → ℝ) →L[ℝ] ℝ} (hA : Continuous A)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    {F : (X → ℝ) → ℝ} (hF : HasExpGrowth F) : ContDiff ℝ ∞ (tiltedRaw μ A F) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun z => (tiltedRaw_deriv hm hA hC hbound hF z).1.differentiableAt
      |>.continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun z => (tiltedRaw_deriv hm hA hC hbound hF z).1.differentiableAt, by simp, fun v => ?_⟩
    have he : (fun z => fderiv ℝ (tiltedRaw μ A F) z v) =
        tiltedRaw μ A (fun x => F x * A x v) := by
      funext z
      obtain ⟨hd, hi⟩ := tiltedRaw_deriv hm hA hC hbound hF z
      rw [hd.fderiv, ContinuousLinearMap.integral_apply hi]
      unfold tiltedRaw
      simp only [smul_apply, smul_eq_mul, mul_assoc]
    rw [he]
    exact ih (calcExpGrowth_mul hF (tiltGrowth_linear hA hC hbound v))

/-- A tilted expectation of an exponentially bounded continuous observable is
smooth when the linear tilt has at most linear growth. -/
public theorem calcTiltedMoment_smooth {μ : Measure (X → ℝ)} [NeZero μ]
    (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {A : (X → ℝ) → (J → ℝ) →L[ℝ] ℝ} (hA : Continuous A)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    {F : (X → ℝ) → ℝ} (hF : HasExpGrowth F) :
    ContDiff ℝ ∞ (fun z => ∫ x, F x ∂(μ.tilted fun x => A x z)) := by
  have hOne : HasExpGrowth (fun _ : X → ℝ => (1 : ℝ)) := ⟨continuous_const, 1, 0, by simp⟩
  have hPos (z : J → ℝ) : 0 < tiltedRaw μ A (fun _ => 1) z := by
    unfold tiltedRaw
    simp only [mul_one]
    apply integral_exp_pos
    refine ((hm (C * ‖z‖))).mono' ((Real.continuous_exp.comp (hA.clm_apply (continuous_const (y := z)))).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h := (A x).le_opNorm z
    rw [Real.norm_eq_abs] at h
    calc
      A x z ≤ ‖A x‖ * ‖z‖ := (le_abs_self _).trans h
      _ ≤ C * ‖x‖ * ‖z‖ := mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
      _ = _ := by ring
  have hRatio : (fun z => ∫ x, F x ∂(μ.tilted fun x => A x z)) =
      fun z => tiltedRaw μ A F z / tiltedRaw μ A (fun _ => 1) z := by
    funext z
    rw [integral_tilted]
    simp only [tiltedRaw, mul_one, smul_eq_mul, div_eq_mul_inv]
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hRatio]
  exact (tiltedRaw_smooth hm hA hC hbound hF).div (tiltedRaw_smooth hm hA hC hbound hOne)
    (fun z => (hPos z).ne')

end Phi44.Proofs
