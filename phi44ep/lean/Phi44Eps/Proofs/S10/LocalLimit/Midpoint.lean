module

public import Phi44Eps.Proofs.S10.LocalLimit.Cells
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The midpoint estimate on a single cell

Paper, line 3654. Subtract the affine Taylor polynomial before estimating the
quadrature error. The integral of its linear term vanishes by centring.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff

namespace Phi44Eps.Proofs.LocalLimit

private theorem abs_taylor_cell {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    {c v : Space} {ρ A : ℝ} (hρ : 0 ≤ ρ) (hv : v ∈ closedBall c ρ)
    (hA : ∀ w ∈ closedBall c ρ, ‖iteratedFDeriv ℝ 2 f w‖ ≤ A) :
    |f v - f c - fderiv ℝ f c (v - c)| ≤ A * ‖v - c‖ ^ 2 := by
  let d := v - c
  let l (s : ℝ) : Space := c + s • d
  let F (s : ℝ) := f (l s) - s * fderiv ℝ f c d
  have hc : c ∈ closedBall c ρ := mem_closedBall_self hρ
  have hnon := (norm_nonneg _).trans (hA c hc)
  have hl (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : l s ∈ closedBall c ρ := by
    have h : ‖s • d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    rw [mem_closedBall, dist_eq_norm, show l s - c = s • d by dsimp [l]; abel]
    exact h.trans (mem_closedBall_iff_norm.mp hv)
  have hd (s : ℝ) :
      HasDerivAt F ((fderiv ℝ f (l s) - fderiv ℝ f c) d) s := by
    have hls : HasDerivAt l d s := by
      simpa only [l, one_smul, id_eq] using ((hasDerivAt_id s).smul_const d).const_add c
    have hg := ((hf.differentiable (by norm_num) (l s)).hasFDerivAt.comp_hasDerivAt s hls)
    have H := hg.sub ((hasDerivAt_id s).mul_const (fderiv ℝ f c d))
    change HasDerivAt (fun y => f (l y) - y * fderiv ℝ f c d)
      (fderiv ℝ f (l s) d - 1 * fderiv ℝ f c d) s at H
    simpa only [F, sub_apply, one_mul] using H
  have hlip (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ f (l s) - fderiv ℝ f c‖ ≤ A * ‖d‖ := by
    have hh := (convex_closedBall c ρ).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ f) (C := A)
      (fun z _ => ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt)
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
        exact hA z hz) hc (hl s hs)
    have hdiff : l s - c = s • d := by dsimp [l]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs.2) hnon)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F)
    (C := A * ‖d‖ ^ 2) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => by
      refine ((fderiv ℝ f (l s) - fderiv ℝ f c).le_opNorm d).trans ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlip s ⟨hs.1, hs.2.le⟩) (norm_nonneg _))
  have h₁ : l 1 = v := by simp [l, d, add_comm c]
  have h₀ : l 0 = c := by simp [l]
  simpa only [F, h₁, h₀, one_mul, zero_mul, sub_zero, Real.norm_eq_abs, sub_right_comm] using hh

/-- Under a second derivative bound on the ball containing the cell, the error
is bounded by the volume of the cell times the second derivative bound times r⁻². -/
public theorem abs_midpoint_cell {r : ℝ} (hr : 0 < r) (x : Site) {f : Space → ℝ}
    (hf : ContDiff ℝ 2 f) {A : ℝ}
    (hA : ∀ v ∈ closedBall (scaledSite r x) r⁻¹, ‖iteratedFDeriv ℝ 2 f v‖ ≤ A) :
    |(r⁻¹ ^ 3) * f (scaledSite r x) - ∫ v in cell r x, f v| ≤ r⁻¹ ^ 3 * (A * r⁻¹ ^ 2) := by
  let c := scaledSite r x
  let B := closedBall c r⁻¹
  let L (v : Space) := fderiv ℝ f c (v - c)
  have hB : cell r x ⊆ B := fun v hv => mem_closedBall_iff_norm.mpr (norm_mem_cell hr hv)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA c (mem_closedBall_self (by positivity)))
  have hi {g : Space → ℝ} (hg : Continuous g) : IntegrableOn g (cell r x) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall c r⁻¹)).mono_set hB
  have hL : Continuous L := by unfold L; fun_prop
  have hm : volume.real (cell r x) = r⁻¹ ^ 3 := by
    rw [Measure.real, volume_cell hr, ENNReal.toReal_ofReal (by positivity)]
  have he : ∫ v in cell r x, (f v - f c - L v) = (∫ v in cell r x, f v) - r⁻¹ ^ 3 * f c := by
    have hconst := hi (g := fun _ => f c) continuous_const
    have H₁ := integral_sub (hi hf.continuous) hconst
    have H₂ := integral_sub ((hi hf.continuous).sub hconst) (hi hL)
    simp only [Pi.sub_apply] at H₁ H₂
    rw [H₂, H₁, setIntegral_const, hm, smul_eq_mul]
    change _ - (∫ v in cell r x, fderiv ℝ f c (v - scaledSite r x)) = _
    rw [integral_cell_linear hr, sub_zero]
  have hpt (v : Space) (hv : v ∈ cell r x) : |f v - f c - L v| ≤ A * r⁻¹ ^ 2 :=
    (abs_taylor_cell hf (by positivity) (hB hv) hA).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_mem_cell hr hv) _) hA0)
  rw [abs_sub_comm, ← he, ← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const
    (by rw [volume_cell hr]; exact ENNReal.ofReal_lt_top)
    (fun v hv => by simpa only [Real.norm_eq_abs] using hpt v hv)).trans_eq (by rw [hm, mul_comm])

end Phi44Eps.Proofs.LocalLimit
