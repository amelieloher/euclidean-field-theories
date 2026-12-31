module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Taylor expansion for the formula for means

A step of `ItoMean.Stmt`: the expansion of `G(t, z + g + r)` at `(s,z)`, to second order in the noise `g` and to first order in the drift `r` and in the time. The error is
controlled by the oscillation `ε` of `∂_tG`, `DG` and `D²G`, so only continuity of the second derivative is needed.
-/

open Set

namespace Phi44Eps.Proofs.MeanIto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The error of the expansion of `G(t, z + (g + r))` at `(s,z)`. -/
@[expose] public noncomputable def taylorError (G Gt : ℝ → E → ℝ) (G₁ : ℝ → E → E →L[ℝ] ℝ) (G₂ : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (s t : ℝ) (z g r : E) : ℝ :=
  G t (z + (g + r)) - G s z - ((t - s) * Gt s z + G₁ s z r + G₁ t z g + G₂ s z g g / 2)

/-- The error is at most `ε(t - s + |g|² + |r|)` if the derivatives vary by at most `ε`. -/
public theorem taylorError_le {G Gt : ℝ → E → ℝ} {G₁ : ℝ → E → E →L[ℝ] ℝ} {G₂ : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ} {s t ε : ℝ} {z g r : E}
    (hst : s ≤ t) (hG : ∀ u ∈ Icc s t, HasDerivWithinAt (fun v => G v z) (Gt u z) (Icc s t) u)
    (hG₁ : ∀ w, HasFDerivAt (G t) (G₁ t w) w) (hG₂ : ∀ w, HasFDerivAt (G₁ t) (G₂ t w) w)
    (h0 : ∀ u ∈ Icc s t, |Gt u z - Gt s z| ≤ ε)
    (h1 : ∀ w, ‖w - z‖ ≤ ‖g‖ + ‖r‖ → ‖G₁ t w - G₁ s z‖ ≤ ε) (h2 : ∀ w, ‖w - z‖ ≤ ‖g‖ + ‖r‖ → ‖G₂ t w - G₂ s z‖ ≤ ε) :
    |taylorError G Gt G₁ G₂ s t z g r| ≤ ε * ((t - s) + ‖g‖ ^ 2 + ‖r‖) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h0 s (left_mem_Icc.2 hst))
  have hball : Convex ℝ (Metric.closedBall z (‖g‖ + ‖r‖)) := convex_closedBall _ _
  have hz : z ∈ Metric.closedBall z (‖g‖ + ‖r‖) := Metric.mem_closedBall_self (by positivity)
  have mem {w : E} (hw : w ∈ Metric.closedBall z (‖g‖ + ‖r‖)) : ‖w - z‖ ≤ ‖g‖ + ‖r‖ := by rwa [← dist_eq_norm]
  have hzg : z + g ∈ Metric.closedBall z (‖g‖ + ‖r‖) := by simp [dist_eq_norm]
  have hzgr : z + (g + r) ∈ Metric.closedBall z (‖g‖ + ‖r‖) := by simpa [dist_eq_norm] using norm_add_le g r
  -- the time
  have e0 : |G t z - G s z - (t - s) * Gt s z| ≤ ε * (t - s) := by
    have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => G u z - u * Gt s z) (f' := fun u => Gt u z - 1 * Gt s z) (C := ε)
      (fun u hu => (hG u hu).sub ((hasDerivWithinAt_id u _).mul_const _)) (fun u hu => by simpa using h0 u hu)
      (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hst)] at h
    convert h using 2
    ring
  -- the drift
  have e1 : |G t (z + (g + r)) - G t (z + g) - G₁ s z r| ≤ ε * ‖r‖ := by
    have h := hball.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := G t) (f' := G₁ t) (φ := G₁ s z) (C := ε)
      (fun w _ => (hG₁ w).hasFDerivWithinAt) (fun w hw => h1 w (mem hw)) hzg hzgr
    rwa [show z + (g + r) - (z + g) = r by abel, Real.norm_eq_abs] at h
  -- the noise
  have e2 : |G t (z + g) - G t z - G₁ t z g - G₂ s z g g / 2| ≤ ε * ‖g‖ ^ 2 := by
    have hseg (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : z + θ • g ∈ Metric.closedBall z (‖g‖ + ‖r‖) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
      nlinarith only [hθ.2, norm_nonneg g, norm_nonneg r]
    have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ => G t (z + θ • g) - θ * G₁ t z g - θ ^ 2 * (G₂ s z g g / 2))
        ((G₁ t (z + θ • g) - G₁ t z - G₂ s z (θ • g)) g) θ := by
      have hl : HasDerivAt (fun θ : ℝ => z + θ • g) g θ := by simpa using ((hasDerivAt_id θ).smul_const g).const_add z
      have h := (((hG₁ (z + θ • g)).comp_hasDerivAt θ hl).sub ((hasDerivAt_id θ).mul_const (G₁ t z g))).sub
        ((hasDerivAt_pow 2 θ).mul_const (G₂ s z g g / 2))
      refine h.congr_deriv ?_
      simp only [sub_apply, map_smul, smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε * ‖g‖ ^ 2) (fun θ _ => (hd θ).hasDerivWithinAt)
      (fun θ hθ => by
        have h := hball.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := G₁ t) (f' := G₂ t) (φ := G₂ s z) (C := ε)
          (fun w _ => (hG₂ w).hasFDerivWithinAt) (fun w hw => h2 w (mem hw)) hz (hseg θ hθ)
        rw [add_sub_cancel_left] at h
        have hθg : ‖θ • g‖ ≤ ‖g‖ := by
          rw [norm_smul, Real.norm_of_nonneg hθ.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
        calc
          _ ≤ ‖G₁ t (z + θ • g) - G₁ t z - G₂ s z (θ • g)‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ε * ‖g‖) * ‖g‖ := by gcongr; exact h.trans (by gcongr)
          _ = _ := by ring)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, one_smul, one_mul, one_pow, zero_smul, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h
    convert h using 2
    ring
  have hsum : taylorError G Gt G₁ G₂ s t z g r = (G t z - G s z - (t - s) * Gt s z) + (G t (z + (g + r)) - G t (z + g) - G₁ s z r) +
      (G t (z + g) - G t z - G₁ t z g - G₂ s z g g / 2) := by
    simp only [taylorError]
    ring
  rw [hsum]
  refine (abs_add_three _ _ _).trans ((add_le_add_three e0 e1 e2).trans_eq ?_)
  ring

end Phi44Eps.Proofs.MeanIto
