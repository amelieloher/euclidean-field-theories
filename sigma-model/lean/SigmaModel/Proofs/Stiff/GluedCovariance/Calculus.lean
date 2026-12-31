module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GluedCovariance: second derivatives and twice primitives (for P2:L2784–2798)

General facts: the second derivative along a linear map and of a convex function, the bound of a
positive symmetric form, and the twice primitive `∫₀ʳ (r - t) k t` of a density.

The two facts on the second derivative of a convex function and on positive forms follow the
corresponding ones in `SigmaModel/Proofs/Stiff/Convexity/Derivatives.lean`.
-/

public section

namespace SigmaModel.GluedCovariance

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second derivative along a continuous linear map. -/
theorem fderiv2_comp_clm {f : F → ℝ} (hf : ContDiff ℝ 2 f) (L : E →L[ℝ] F) (x u w : E) :
    fderiv ℝ (fderiv ℝ fun y => f (L y)) x u w = fderiv ℝ (fderiv ℝ f) (L x) (L u) (L w) := by
  have e1 : (fderiv ℝ fun y => f (L y)) = fun y => (fderiv ℝ f (L y)).comp L := by
    funext y
    exact (((hf.differentiable (by simp) (L y)).hasFDerivAt).comp y L.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (L x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) _
  have h1 : HasFDerivAt (fun y => fderiv ℝ f (L y)) ((fderiv ℝ (fderiv ℝ f) (L x)).comp L) x :=
    hd.hasFDerivAt.comp x L.hasFDerivAt
  have h2 := h1.clm_comp (hasFDerivAt_const L x)
  rw [e1, h2.fderiv]
  simp

/-- A convex function has a nonnegative second derivative. -/
theorem fderiv2_self_nonneg {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hf : ContDiff ℝ 2 f)
    (x h : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) x h h := by
  have hφ : ConvexOn ℝ univ (fun t : ℝ => f (x + t • h)) := by
    have := hc.comp_affineMap (AffineMap.lineMap x (x + h) : ℝ →ᵃ[ℝ] E)
    rw [preimage_univ] at this
    exact this.congr fun t _ => by simp [AffineMap.lineMap_apply_module', add_comm]
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + t • h) h) t :=
    fun t => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : HasFDerivAt (fun y => fderiv ℝ f y h)
      ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp x
      (hdf.differentiable (by simp) x).hasFDerivAt
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • h) h)
      (fderiv ℝ (fderiv ℝ f) x h h) 0 := hg.hasLineDerivAt h
  have hm : Monotone (deriv fun t : ℝ => f (x + t • h)) :=
    monotoneOn_univ.mp (hφ.monotoneOn_deriv fun t _ => (hd1 t).differentiableAt)
  rw [show (deriv fun t : ℝ => f (x + t • h)) = fun t => fderiv ℝ f (x + t • h) h from
    funext fun t => (hd1 t).deriv] at hm
  have := hm.deriv_nonneg (x := 0)
  rwa [hd2.deriv] at this

/-- A symmetric positive form is bounded by the bound of its quadratic form. -/
theorem abs_form_le (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v) (h0 : ∀ v, 0 ≤ B v v)
    {κ : ℝ} (hκ : 0 ≤ κ) (h1 : ∀ v, B v v ≤ κ * ‖v‖ ^ 2) (v w : E) :
    |B v w| ≤ κ * ‖v‖ * ‖w‖ := by
  have hd : discrim (B w w) (2 * B v w) (B v v) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have h := h0 (v + t • w)
    have he : B (v + t • w) (v + t • w) =
        B w w * (t * t) + 2 * B v w * t + B v v := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hs w v]
      ring
    rwa [he] at h
  rw [discrim] at hd
  have h2 : (B v w) ^ 2 ≤ B v v * B w w := by nlinarith
  have h3 : B v v * B w w ≤ (κ * ‖v‖ ^ 2) * (κ * ‖w‖ ^ 2) :=
    mul_le_mul (h1 v) (h1 w) (h0 w) (by positivity)
  have h4 : (B v w) ^ 2 ≤ (κ * ‖v‖ * ‖w‖) ^ 2 := by
    refine (h2.trans h3).trans_eq ?_
    ring
  exact abs_le_of_sq_le_sq h4 (by positivity)

/-! ## Twice primitives -/

/-- The primitive from zero. -/
@[expose] noncomputable def primZero (k : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, k t

/-- The twice primitive from zero. -/
@[expose] noncomputable def secondPrim (k : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, (r - t) * k t

theorem hasDerivAt_primZero {k : ℝ → ℝ} (hk : Continuous k) (r : ℝ) :
    HasDerivAt (primZero k) (k r) r :=
  (hk.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem secondPrim_eq {k : ℝ → ℝ} (hk : Continuous k) (r : ℝ) :
    secondPrim k r = r * primZero k r - primZero (fun t => t * k t) r := by
  unfold secondPrim primZero
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun t _ => by ring
  · exact (continuous_const.mul hk).intervalIntegrable _ _
  · exact (continuous_id.mul hk).intervalIntegrable _ _

theorem hasDerivAt_secondPrim {k : ℝ → ℝ} (hk : Continuous k) (r : ℝ) :
    HasDerivAt (secondPrim k) (primZero k r) r := by
  have e : secondPrim k = fun r => r * primZero k r - primZero (fun t => t * k t) r :=
    funext (secondPrim_eq hk)
  rw [e]
  refine (((hasDerivAt_id r).mul (hasDerivAt_primZero hk r)).sub
    (hasDerivAt_primZero (continuous_id.mul hk) r)).congr_deriv ?_
  simp

theorem contDiff_primZero {k : ℝ → ℝ} (hk : ContDiff ℝ (↑(⊤ : ℕ∞)) k) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (primZero k) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (hasDerivAt_primZero hk.continuous r).differentiableAt, ?_⟩
  rw [show deriv (primZero k) = k from funext fun r => (hasDerivAt_primZero hk.continuous r).deriv]
  exact hk

theorem contDiff_secondPrim {k : ℝ → ℝ} (hk : ContDiff ℝ (↑(⊤ : ℕ∞)) k) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (secondPrim k) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (hasDerivAt_secondPrim hk.continuous r).differentiableAt, ?_⟩
  rw [show deriv (secondPrim k) = primZero k from
    funext fun r => (hasDerivAt_secondPrim hk.continuous r).deriv]
  exact contDiff_primZero hk

/-- A smooth function with compact support has temperate growth. -/
theorem temperate_of_compactSupport {f : E → F} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hs : HasCompactSupport f) : Function.HasTemperateGrowth f := by
  refine ⟨hf, fun n => ?_⟩
  obtain ⟨C, hC⟩ := (hs.iteratedFDeriv n).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  exact ⟨0, C, fun x => by simpa using hC x⟩

end SigmaModel.GluedCovariance
