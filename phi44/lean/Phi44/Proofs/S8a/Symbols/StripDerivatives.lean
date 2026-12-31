module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivatives along the real directions in a complex strip

Cauchy's estimate applies along each complex line. Applying it to
differences of real translates controls the change of the derivative
along real momenta.
-/

open Metric Complex

namespace Phi44.Proofs.Symbols

/-- Coordinatewise inclusion of the real momentum into the complex momentum. -/
@[expose] public noncomputable def realMomentum : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun j => ofRealCLM.comp (ContinuousLinearMap.proj j)

public theorem realMomentum_apply (q : Fin 4 → ℝ) (j : Fin 4) :
    realMomentum q j = (q j : ℂ) := rfl

public theorem realMomentum_norm (q : Fin 4 → ℝ) : ‖realMomentum q‖ = ‖q‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun j => by
      rw [realMomentum_apply, norm_real]
      exact norm_le_pi_norm q j
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (realMomentum q))).mpr fun j => by
      simpa only [realMomentum_apply, norm_real] using norm_le_pi_norm (realMomentum q) j

private theorem cauchy_fderiv {F : (Fin 4 → ℂ) → ℂ} {z : Fin 4 → ℂ} {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B)
    (hF : ∀ w ∈ closedBall z r, DifferentiableAt ℂ F w)
    (hbound : ∀ w ∈ closedBall z r, ‖F w‖ ≤ B) :
    ‖fderiv ℂ F z‖ ≤ B / r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hB hr.le)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let R := r / ‖v‖
  let G (u : ℂ) := F (z + u • v)
  have hp := norm_pos_iff.mpr hv
  have hR : 0 < R := div_pos hr hp
  have hmap (u : ℂ) (hu : u ∈ closedBall 0 R) : z + u • v ∈ closedBall z r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
    have hh := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hu) hp.le
    rwa [div_mul_cancel₀ _ hp.ne'] at hh
  have hg : DiffContOnCl ℂ G (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']
    exact fun u hu => ((hF _ (hmap u hu)).comp u (by fun_prop)).differentiableWithinAt
  have hd := norm_deriv_le_of_forall_mem_sphere_norm_le hR hg
    (fun u hu => hbound _ (hmap u (sphere_subset_closedBall hu)))
  have he : deriv G 0 = fderiv ℂ F z v := by
    have hl : HasDerivAt (fun u : ℂ => z + u • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have hFz := hF (z + (0 : ℂ) • v) (by simpa only [zero_smul, add_zero] using mem_closedBall_self (x := z) hr.le)
    have hc := hFz.hasFDerivAt.comp_hasDerivAt 0 hl
    have he : G = F ∘ (fun u : ℂ => z + u • v) := rfl
    rw [he, hc.deriv, zero_smul, add_zero]
  rw [he] at hd
  exact hd.trans_eq (by dsimp only [R]; field_simp [hr.ne', hp.ne'])

public theorem strip_fderiv_change {F : (Fin 4 → ℂ) → ℂ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hF : ∀ w, (∀ j, |(w j).im| < r) → DifferentiableAt ℂ F w ∧ ‖F w‖ ≤ B)
    (q : Fin 4 → ℝ) :
    ‖fderiv ℂ F (realMomentum q) - fderiv ℂ F 0‖ ≤ (16 * B / r ^ 2) * ‖q‖ := by
  let ρ := r / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsmall (z : Fin 4 → ℂ) (hz : ‖z‖ ≤ ρ) (j : Fin 4) : |(z j).im| ≤ ρ :=
    (abs_im_le_norm _).trans ((norm_le_pi_norm z j).trans hz)
  have hlocal (z : Fin 4 → ℂ) (hz : ∀ j, |(z j).im| ≤ ρ) :
      ‖fderiv ℂ F z‖ ≤ B / ρ := by
    have hh (w : Fin 4 → ℂ) (hw : w ∈ closedBall z ρ) (j : Fin 4) : |(w j).im| < r := by
      have hb := hsmall (w - z) (mem_closedBall_iff_norm.mp hw) j
      rw [Pi.sub_apply, sub_im] at hb
      exact ((abs_sub_abs_le_abs_sub _ _).trans hb |> sub_le_iff_le_add.mp).trans_lt
        (by have := hz j; dsimp only [ρ] at *; linarith)
    exact cauchy_fderiv hρ hB (fun w hw => (hF w (hh w hw)).1) fun w hw => (hF w (hh w hw)).2
  have hline (z : Fin 4 → ℂ) (hz : ‖z‖ ≤ ρ) :
      ‖F (realMomentum q + z) - F z‖ ≤ B / ρ * ‖q‖ := by
    let V := realMomentum q
    let G (u : ℝ) := F (z + (u : ℂ) • V)
    have hi (u : ℝ) (j : Fin 4) : |((z + (u : ℂ) • V) j).im| ≤ ρ := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, V, realMomentum_apply, add_im,
        mul_im, ofReal_im, mul_zero, zero_mul, add_zero] using hsmall z hz j
    have hG (u : ℝ) : HasDerivAt G (fderiv ℂ F (z + (u : ℂ) • V) V) u := by
      have hf := (hF _ (fun j => (hi u j).trans_lt (by dsimp [ρ]; linarith))).1
      have hl : HasDerivAt (fun u : ℝ => z + (u : ℂ) • V) V u := by
        simpa only [ofRealCLM_apply, ofReal_one, one_smul] using (ofRealCLM.hasDerivAt (x := u)).smul_const V |>.const_add z
      exact (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hl
    have hGbound (u : ℝ) : ‖deriv G u‖ ≤ B / ρ * ‖q‖ := by
      rw [(hG u).deriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [← realMomentum_norm q]; exact mul_le_mul_of_nonneg_right (hlocal _ (hi u)) (norm_nonneg _))
    simpa only [G, ofReal_zero, zero_smul, add_zero, ofReal_one, one_smul,
      add_comm z V, sub_zero, norm_one, mul_one] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun u _ => (hG u).differentiableAt) (fun u _ => hGbound u) (Set.mem_univ 0) (Set.mem_univ 1)
  let H (z : Fin 4 → ℂ) := F (realMomentum q + z) - F z
  have hs (z : Fin 4 → ℂ) (hz : z ∈ closedBall 0 ρ) :
      DifferentiableAt ℂ H z ∧ ‖H z‖ ≤ B / ρ * ‖q‖ := by
    have hn := mem_closedBall_zero_iff.mp hz
    have h1 (j : Fin 4) : |(z j).im| < r := (hsmall z hn j).trans_lt (by dsimp [ρ]; linarith)
    have h2 (j : Fin 4) : |((realMomentum q + z) j).im| < r := by
      simpa only [Pi.add_apply, realMomentum_apply, add_im, ofReal_im, zero_add] using h1 j
    exact ⟨((hF _ h2).1.comp z (by fun_prop)).sub (hF z h1).1, hline z hn⟩
  have hder : fderiv ℂ H 0 = fderiv ℂ F (realMomentum q) - fderiv ℂ F 0 := by
    have hh := (hF (realMomentum q) (fun j => by simp [realMomentum_apply, hr])).1
    have h0 := (hF 0 (fun j => by simp [hr])).1
    have g : HasFDerivAt (fun z : Fin 4 → ℂ => realMomentum q + z)
        (ContinuousLinearMap.id ℂ _) 0 := (hasFDerivAt_id _).const_add _
    have hh' : HasFDerivAt F (fderiv ℂ F (realMomentum q)) (realMomentum q + 0) := by
      rw [add_zero]
      exact hh.hasFDerivAt
    have he : H = (F ∘ fun z => realMomentum q + z) - F := rfl
    rw [he, ((hh'.comp 0 g).sub h0.hasFDerivAt).fderiv, ContinuousLinearMap.comp_id]
  rw [← hder]
  exact (cauchy_fderiv hρ (by positivity) (fun w hw => (hs w hw).1) (fun w hw => (hs w hw).2)).trans_eq
    (by dsimp only [ρ]; field_simp [hr.ne']; ring)

end Phi44.Proofs.Symbols
