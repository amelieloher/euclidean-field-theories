module

public import SigmaModel.Proofs.Replace.Caccioppoli.Geometry
public import SigmaModel.Proofs.Replace.Caccioppoli.Euler

/-! Uniform row moments and the quadratic commutator (P2:L1327–1330). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Bg.PathGeometry
open scoped Matrix

noncomputable section

theorem poly_exp_bound {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (1+r)^2 * Real.exp (-a*r) ≤ (1+4/a)^2 * Real.exp (-(a/2)*r) := by
  have h₁ := Real.add_one_le_exp (a*r/4)
  have he : 1 ≤ Real.exp (a*r/4) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have h₂ : r ≤ (4/a)*Real.exp (a*r/4) := by
    have h : a*r ≤ 4*Real.exp (a*r/4) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  have h₃ : 1+r ≤ (1+4/a)*Real.exp (a*r/4) := by
    nlinarith only [he,h₂]
  calc
    _ ≤ ((1+4/a)*Real.exp (a*r/4))^2 * Real.exp (-a*r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ 2) (by positivity)
    _ = _ := by rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, mul_assoc,
      ← Real.exp_add]; rw [show a*r/4+a*r/4 + -a*r = -(a/2)*r by ring]

theorem exp_moment_sum {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, (1+(siteDist x y : ℝ))^2 * Real.exp (-a*siteDist x y) ≤ D := by
  obtain ⟨B,hB,hsum⟩ := CompactTransfer.site_exp_mass (show 0 < a/2 by positivity)
  refine ⟨(1+4/a)^2*B, by positivity, ?_⟩
  intro R _ x
  calc
    _ ≤ ∑ y, (1+4/a)^2 * Real.exp (-(a/2)*siteDist x y) :=
      Finset.sum_le_sum fun y _ => poly_exp_bound ha (by positivity)
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hsum R x

variable {R : ℕ} [NeZero R]

theorem commutator_abs_le {M : Matrix (Site R R) (Site R R) ℝ}
    (hM : M.transpose = M) (η : Site R R → ℝ) (ξ : Site R R → Amb 3) :
    |∑ x, ∑ y, M x y * (η x-η y)^2 * inner ℝ (ξ x) (ξ y)| ≤
      ∑ x, ∑ y, |M x y| * (η x-η y)^2 * ‖ξ y‖^2 := by
  have hs (x y : Site R R) : M y x = M x y := congrFun (congrFun hM x) y
  have hswap : (∑ x, ∑ y, |M x y| * (η x-η y)^2 * ‖ξ x‖^2) =
      ∑ x, ∑ y, |M x y| * (η x-η y)^2 * ‖ξ y‖^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hs, show (η y-η x)^2 = (η x-η y)^2 by ring]
  calc
    _ ≤ ∑ x, ∑ y, |M x y * (η x-η y)^2 * inner ℝ (ξ x) (ξ y)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, |M x y| * (η x-η y)^2 * (‖ξ x‖^2+‖ξ y‖^2)/2 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (η x-η y))]
      calc
        _ ≤ |M x y| * (η x-η y)^2*(‖ξ x‖*‖ξ y‖) := by
          gcongr
          exact abs_real_inner_le_norm _ _
        _ ≤ _ := by
          have h : ‖ξ x‖*‖ξ y‖ ≤ (‖ξ x‖^2+‖ξ y‖^2)/2 := by
            nlinarith [sq_nonneg (‖ξ x‖-‖ξ y‖)]
          rw [mul_div_assoc]
          gcongr
    _ = _ := by
      simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hswap]
      ring

end
end SigmaModel.ReplaceCaccioppoli
