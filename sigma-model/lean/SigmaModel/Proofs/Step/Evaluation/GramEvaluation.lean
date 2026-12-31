module

public import SigmaModel.Statements.Step.Evaluation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! GramEvaluation, absolute evaluation of the weighted coefficients (L1943, L1962). -/

public section

namespace SigmaModel

private theorem letter_bound {X X' : Type} {n : ℕ}
    (ω : Leg X X' → ℝ) (φ : Leg X X' → Amb n) (R : ℝ)
    (hw : ∀ a, 0 ≤ ω a) (hR : 1 ≤ R)
    (hφ : ∀ a, ‖φ a‖ ≤ R * ω a) (s : Sym2 (Leg X X')) :
    |letterEval φ s| ≤ R ^ 2 * letterWeight ω s := by
  induction s using Sym2.inductionOn with
  | _ a b =>
    simp only [letterEval, letterWeight, Sym2.lift_mk]
    calc
      |inner ℝ (φ a) (φ b)| ≤ ‖φ a‖ * ‖φ b‖ := abs_real_inner_le_norm _ _
      _ ≤ (R * ω a) * (R * ω b) :=
        mul_le_mul (hφ a) (hφ b) (norm_nonneg _) (mul_nonneg (by linarith) (hw a))
      _ = R ^ 2 * (ω a * ω b) := by ring

private theorem monomial_bound {X X' : Type} {n : ℕ}
    (F : Gram X X') (ω : Leg X X' → ℝ) (φ : Leg X X' → Amb n)
    (R : ℝ) (d : ℕ) (hw : ∀ a, 0 ≤ ω a) (hR : 1 ≤ R)
    (hφ : ∀ a, ‖φ a‖ ≤ R * ω a)
    (m : Sym2 (Leg X X') →₀ ℕ)
    (hd : MvPowerSeries.coeff m F ≠ 0 → m.sum (fun _ k => k) ≤ d) :
    |F.evalSummand φ m| ≤
      (|MvPowerSeries.coeff m F| * m.prod (fun s k => letterWeight ω s ^ k)) *
        R ^ (2 * d) := by
  classical
  by_cases hc : MvPowerSeries.coeff m F = 0
  · simp [Gram.evalSummand, hc]
  have hw' (s : Sym2 (Leg X X')) : 0 ≤ letterWeight ω s := by
    induction s using Sym2.inductionOn with
    | _ a b => exact mul_nonneg (hw a) (hw b)
  unfold Gram.evalSummand Finsupp.prod
  rw [abs_mul, Finset.abs_prod]
  simp only [abs_pow]
  calc
    |MvPowerSeries.coeff m F| * ∏ s ∈ m.support, |letterEval φ s| ^ m s ≤
        |MvPowerSeries.coeff m F| *
          ∏ s ∈ m.support, (R ^ 2 * letterWeight ω s) ^ m s := by
      gcongr with s hs
      exact letter_bound ω φ R hw hR hφ s
    _ = (|MvPowerSeries.coeff m F| *
          ∏ s ∈ m.support, letterWeight ω s ^ m s) *
          R ^ (2 * m.sum (fun _ k => k)) := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finsupp.sum, pow_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.mul_le_mul_left 2 (hd hc)))
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun s _ => pow_nonneg (hw' s) _)

theorem GramEvaluation.proof : GramEvaluation.Stmt := by
  intro X X' n d F ω N R φ hF hR hφ hd
  have hS (S : Finset (Sym2 (Leg X X') →₀ ℕ)) :
      ∑ m ∈ S, |F.evalSummand φ m| ≤ N * R ^ (2 * d) := by
    calc
      _ ≤ ∑ m ∈ S, (|MvPowerSeries.coeff m F| *
          m.prod (fun s k => letterWeight ω s ^ k)) * R ^ (2 * d) :=
        Finset.sum_le_sum fun m _ => monomial_bound F ω φ R d hF.1 hR hφ m (hd m)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hF.2 S) (pow_nonneg (by linarith) _)
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hS,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hS⟩

end SigmaModel
