module

public import YMFlow.M2.Proofs.CriticalField.LZ.Ops

/-!
# l.criticalfield, helper: the Taylor remainder of order three

For `f` of class `C³` on `(-δ, δ)` with `|f'''| ≤ D` there, `|f(s) - Σ_{k ≤ 2} [s^k]f · s^k| ≤ D|s|³` (`rem3`;
the mean value inequality three times).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

/-- **The remainder of order three.** -/
theorem rem3 {f : ℝ → ℝ} {δ D : ℝ} (hf : ContDiffOn ℝ 3 f (Metric.ball 0 δ))
    (hD : ∀ σ ∈ Metric.ball (0 : ℝ) δ, |iteratedDeriv 3 f σ| ≤ D) {s : ℝ} (hs : |s| < δ) :
    |f s - (taylorCoeff 0 f + taylorCoeff 1 f * s + taylorCoeff 2 f * s ^ 2)| ≤ D * |s| ^ 3 := by
  have hδ : 0 < δ := (abs_nonneg s).trans_lt hs
  have hda : ∀ m : ℕ, m < 3 → ∀ x ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ (iteratedDeriv m f) x := by
    intro m hm x hx
    have h1 := hf.differentiableOn_iteratedDerivWithin (m := m) (by exact_mod_cast hm)
      Metric.isOpen_ball.uniqueDiffOn
    have h2 : DifferentiableOn ℝ (iteratedDeriv m f) (Metric.ball 0 δ) :=
      h1.congr fun y hy => (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hy).symm
    exact h2.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hder : ∀ m : ℕ, m < 3 → ∀ x ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
    intro m hm x hx
    rw [iteratedDeriv_succ]
    exact (hda m hm x hx).hasDerivAt
  set S := Metric.closedBall (0 : ℝ) |s|
  have hSB : S ⊆ Metric.ball 0 δ := Metric.closedBall_subset_ball hs
  have hS : Convex ℝ S := convex_closedBall _ _
  have h0S : (0 : ℝ) ∈ S := Metric.mem_closedBall_self (abs_nonneg s)
  have hmem : ∀ t ∈ S, |t| ≤ |s| := fun t ht => by
    simpa [S, Metric.mem_closedBall, Real.dist_eq] using ht
  have hsS : s ∈ S := by simp [S, Metric.mem_closedBall]
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 (Metric.mem_ball_self hδ))
  set c₁ := iteratedDeriv 1 f 0
  set c₂ := iteratedDeriv 2 f 0
  -- the second derivative
  have st1 : ∀ t ∈ S, ‖iteratedDeriv 2 f t - c₂‖ ≤ D * |s| := by
    intro t ht
    have := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f := iteratedDeriv 2 f)
      (fun x hx => (hder 2 (by norm_num) x (hSB hx)).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hD x (hSB hx)) h0S ht
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hD0)
    rw [sub_zero, Real.norm_eq_abs]; exact hmem t ht
  -- the first derivative
  have st2 : ∀ t ∈ S, ‖(iteratedDeriv 1 f t - t * c₂) - (c₁ - 0 * c₂)‖ ≤ D * |s| * |s| := by
    intro t ht
    have := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => iteratedDeriv 1 f t - t * c₂)
      (f' := fun x => iteratedDeriv 2 f x - c₂)
      (fun x hx => (((hder 1 (by norm_num) x (hSB hx)).sub ((hasDerivAt_id x).mul_const c₂)).congr_deriv
        (by simp)).hasDerivWithinAt) st1 h0S ht
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD0 (abs_nonneg _)))
    rw [sub_zero, Real.norm_eq_abs]; exact hmem t ht
  -- the function
  have st3 := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - t * c₁ - t ^ 2 / 2 * c₂) (f' := fun x => (iteratedDeriv 1 f x - x * c₂) - (c₁ - 0 * c₂))
    (fun x hx => by
      have h0 := hder 0 (by norm_num) x (hSB hx)
      rw [iteratedDeriv_zero] at h0
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * c₂) (x * c₂) x := by
        have := ((hasDerivAt_pow 2 x).div_const 2).mul_const c₂
        refine this.congr_deriv ?_
        push_cast; ring
      refine (((h0.sub ((hasDerivAt_id x).mul_const c₁)).sub h1).congr_deriv ?_).hasDerivWithinAt
      simp only [zero_add, one_mul, zero_mul, sub_zero]; ring) st2 h0S hsS
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at st3
  have e : f s - (taylorCoeff 0 f + taylorCoeff 1 f * s + taylorCoeff 2 f * s ^ 2) =
      (f s - s * c₁ - s ^ 2 / 2 * c₂) - (f 0 - 0 * c₁ - 0 ^ 2 / 2 * c₂) := by
    simp only [taylorCoeff, iteratedDeriv_zero, Nat.factorial, Nat.cast_one, div_one, c₁, c₂]
    push_cast; ring
  rw [e]
  calc _ ≤ D * |s| * |s| * |s| := st3
    _ = D * |s| ^ 3 := by ring

end YMFlow.M2.Proofs.CriticalField
