module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith

/-! # Time-weight Taylor bound in B (P2:L4162–4171 replacement). -/

public section

namespace SigmaModel.JoinWalk

/-- second order Taylor bound for the weights -/
theorem weight_taylor {μ : ℝ → ℝ} (hμ : ContDiff ℝ 2 μ) {T U : ℝ} (hU : 0 ≤ U)
    (h2 : ∀ t ∈ Set.Icc 0 T, |deriv (deriv μ) t| ≤ U) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) : |μ t - μ s - (t - s) * deriv μ s| ≤ U * (t - s) ^ 2 := by
  have d1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have d2 : Differentiable ℝ (deriv μ) := by
    have : ContDiff ℝ 1 (deriv μ) := ((contDiff_succ_iff_deriv (n := 1)).1 (by
      rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]; exact hμ)).2.2
    exact this.differentiable (by norm_num)
  have e1 : ∀ u ∈ Set.Icc s t, |deriv μ u - deriv μ s| ≤ U * (t - s) := by
    intro u hu
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv μ) (s := Set.Icc 0 T) (C := U)
      (x := s) (y := u) (fun x _ => d2 x) (fun x hx => by simpa using h2 x hx) (convex_Icc _ _)
      ⟨hs, hst.trans ht⟩ ⟨hs.trans hu.1, hu.2.trans ht⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1] : 0 ≤ u - s)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hU)
  let φ : ℝ → ℝ := fun u => μ u - u * deriv μ s
  have dφ : ∀ u, HasDerivAt φ (deriv μ u - deriv μ s) u := fun u => by
    have := (d1 u).hasDerivAt.sub ((hasDerivAt_id' u).mul_const (deriv μ s))
    rw [one_mul] at this
    exact this
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.Icc s t) (C := U * (t - s))
    (x := s) (y := t) (fun x _ => (dφ x).differentiableAt)
    (fun x hx => by rw [(dφ x).deriv]; exact e1 x hx) (convex_Icc _ _) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - s)] at this
  have e : φ t - φ s = μ t - μ s - (t - s) * deriv μ s := by simp only [φ]; ring
  rw [e] at this; linarith

end SigmaModel.JoinWalk
