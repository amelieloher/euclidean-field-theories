module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import SigmaModel.Defs.FieldLimit.Basic

/-! # L¹ differentiation through the linear field test, L8186–L8191. -/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel.FieldCouplingProof

/-- Pointwise differentiation of integrable profiles gives the derivative
after any linear map bounded on the integrable profile domain. -/
theorem profile_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Y : (E2 → ℝ) →ₗ[ℝ] F) (C : ℝ)
    (hY : ∀ f, Integrable f → ‖Y f‖ ≤ C * ∫ x, |f x|)
    {s : Set ℝ} (hs : Convex ℝ s) (g v : ℝ → E2 → ℝ)
    (hg : ∀ t ∈ s, Integrable (g t)) (hv : ∀ t ∈ s, Integrable (v t))
    (b : E2 → ℝ) (hb : Integrable b)
    (hderiv : ∀ t ∈ s, ∀ x, HasDerivWithinAt (fun u => g u x) (v t x) s t)
    (hbound : ∀ t ∈ s, ∀ x, |v t x| ≤ b x)
    (t : ℝ) (ht : t ∈ s) :
    HasDerivWithinAt (fun u => Y (g u)) (Y (v t)) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l := 𝓝[s \ {t}] t
  let D (u : ℝ) : E2 → ℝ := slope g t u - v t
  have hD (u : ℝ) (hu : u ∈ s \ {t}) : Integrable (D u) := by
    unfold D
    rw [slope_def_module]
    exact (((hg u hu.1).sub (hg t ht)).const_mul _).sub (hv t ht)
  have hbound' (u : ℝ) (hu : u ∈ s \ {t}) (x : E2) : |D u x| ≤ 2 * b x := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => g u x) (f' := fun u => v u x)
      (fun z hz => hderiv z hz x) (fun z hz => hbound z hz x) hs ht hu.1
    have hne : u - t ≠ 0 := sub_ne_zero.mpr hu.2
    have hslope : |slope g t u x| ≤ b x := by
      rw [slope_def_module, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_inv]
      calc
        _ ≤ |u - t|⁻¹ * (b x * |u - t|) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by field_simp
    unfold D
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by linarith [hslope, hbound t ht x])
  have hlim : Tendsto (fun u => ∫ x, |D u x|) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (l := l) (F := fun u x => |D u x|) (f := fun _ => (0 : ℝ)) (fun x => 2 * b x)
      ?_ ?_ (hb.const_mul 2) ?_
    · simpa using h
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := s \ {t})] with u hu
      exact (hD u hu).abs.1
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := s \ {t})] with u hu
      exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hbound' u hu x
    · refine ae_of_all _ fun x => ?_
      have h := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv t ht x)
      have he (u : ℝ) : D u x = slope (fun u => g u x) t u - v t x := by
        simp [D, slope_def_module]
      simp_rw [he]
      rw [← abs_zero (α := ℝ)]
      exact (continuous_abs.tendsto (0 : ℝ)).comp
        (by simpa only [sub_self] using h.sub_const (v t x))
  have hnorm : Tendsto (fun u => ‖slope (fun u => Y (g u)) t u - Y (v t)‖) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hlim.const_mul C)
    filter_upwards [self_mem_nhdsWithin (a := t) (s := s \ {t})] with u hu
    have he : slope (fun u => Y (g u)) t u - Y (v t) = Y (D u) := by
      simp [D, slope_def_module, map_sub, map_smul]
    rw [he]
    exact hY _ (hD u hu)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end SigmaModel.FieldCouplingProof

