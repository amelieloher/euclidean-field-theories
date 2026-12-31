module

public import Mathlib.Analysis.Calculus.Taylor

/-! Reading a quadratic bound at alignment as a second derivative bound
(L7005–L7015). -/

public section

namespace SigmaModel

open Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differentiable function bounded by a quadratic near zero has zero
value and derivative there. -/
theorem deriv_zero_of_quadratic_bound (f : ℝ → E) (B : ℝ)
    (hf : DifferentiableAt ℝ f 0)
    (hB : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ ≤ B * t ^ 2) :
    f 0 = 0 ∧ deriv f 0 = 0 := by
  have h0 : f 0 = 0 := by
    simpa using mem_of_mem_nhds hB
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • f t) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    convert h using 1
    funext t
    simp [slope_def_module, h0]
  have hlim' : Tendsto (fun t : ℝ => B * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => B * |t|) := continuous_const.mul continuous_abs
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hle : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • f t‖ ≤ B * |t| := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hB, self_mem_nhdsWithin] with t ht hne
    have ht0 : t ≠ 0 := hne
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    refine (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
    rw [← sq_abs t]
    field_simp [abs_ne_zero.mpr ht0]
  have h := le_of_tendsto_of_tendsto hlim.norm hlim' hle
  exact ⟨h0, norm_eq_zero.mp (le_antisymm h (norm_nonneg _))⟩

/-- A pointwise quadratic bound at alignment controls the second derivative.
Only local twice continuous differentiability is required. -/
theorem norm_iteratedDeriv_two_le_of_quadratic_bound (f : ℝ → E) (B : ℝ)
    (hf : ContDiffAt ℝ 2 f 0)
    (hB : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ ≤ B * t ^ 2) :
    ‖iteratedDeriv 2 f 0‖ ≤ 2 * B := by
  obtain ⟨h0, hd0⟩ := deriv_zero_of_quadratic_bound f B
    (hf.differentiableAt (by norm_num)) hB
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let A := Metric.ball (0 : ℝ) r
  have hA0 : (0 : ℝ) ∈ A := Metric.mem_ball_self hr
  have hAo : IsOpen A := Metric.isOpen_ball
  have hAc : Convex ℝ A := convex_ball _ _
  have hA : ContDiffOn ℝ 2 f A := hfs.mono hsub
  have hT := taylor_tendsto hAc hA0 hA
  rw [nhdsWithin_eq_nhds.mpr (hAo.mem_nhds hA0)] at hT
  have hTaylor (t : ℝ) :
      taylorWithinEval f 2 A 0 t = (t ^ 2 / 2) • iteratedDeriv 2 f 0 := by
    rw [taylorWithinEval_succ f 1 A 0 t, taylorWithinEval_succ f 0 A 0 t]
    simp only [taylor_within_zero_eval, h0, iteratedDerivWithin_of_isOpen hAo hA0,
      iteratedDeriv_one, hd0, zero_add, sub_zero]
    norm_num [Nat.factorial]
    congr 1
    ring
  simp only [sub_zero, hTaylor] at hT
  have hT' := hT.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hlim : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • f t) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) • iteratedDeriv 2 f 0)) := by
    have hh := hT'.add
      (tendsto_const_nhds (x := (1 / 2 : ℝ) • iteratedDeriv 2 f 0) :
        Tendsto (fun _ : ℝ => (1 / 2 : ℝ) • iteratedDeriv 2 f 0) (𝓝[≠] 0)
          (𝓝 ((1 / 2 : ℝ) • iteratedDeriv 2 f 0)))
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [smul_sub, smul_smul]
    have he : (t ^ 2)⁻¹ * (t ^ 2 / 2) = (1 / 2 : ℝ) := by field_simp
    rw [he, sub_add_cancel]
  have hle : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖(t ^ 2)⁻¹ • f t‖ ≤ B := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hB, self_mem_nhdsWithin] with t ht hne
    have ht0 : t ≠ 0 := hne
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
    field_simp
  have hh := le_of_tendsto hlim.norm hle
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] at hh
  linarith

end SigmaModel
