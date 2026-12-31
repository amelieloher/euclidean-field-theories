module

public import Phi44.Proofs.S12.Metric.InductionInputs
public import Phi44.Proofs.S12.Metric.ZeroForm
import Phi44.Proofs.S7b.Contract.Growth

/-!
# Growth and summability at the terminal level

The induction bounds at every depth give (e.growthQ) at the weaker
rate required by the shift proposition. The sum in (e.Qhyp) is bounded
by the full tuned sum from the initial level.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

/-- Truncating the square-coupling sum to any partial segment. -/
public theorem metric_sum_couplings {i j M : ℕ} (hj : j ≤ M) (gm : ℕ → ℝ)
    {C : ℝ} (h : ∑ l ∈ Icc i M, gm l ^ 2 ≤ C * gm i) :
    ∑ l ∈ Ico i j, gm l ^ 2 ≤ C * gm i := by
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    have hh := mem_Ico.mp hl
    exact mem_Icc.mpr ⟨hh.1, hh.2.le.trans hj⟩
  · exact fun _ _ _ => sq_nonneg _

/-- Adding the square of the current coupling gives the next partial
sum of squares, as used in the one-step state. -/
public theorem metric_sum_couplings_succ {i j : ℕ} (hij : i ≤ j) (gm : ℕ → ℝ) :
    (∑ l ∈ Ico i j, gm l ^ 2) + gm j ^ 2 = ∑ l ∈ Ico i (j + 1), gm l ^ 2 := by
  rw [sum_Ico_succ_top hij]

/-- At the shift rate, the fine form and its derivative are both
bounded by three times the induction constant. -/
public theorem metric_shift_growth {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    [IsProbabilityMeasure μ] {b r K g a E : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hg : 0 ≤ g) (hE : 0 ≤ E)
    (hsmall : (2 * convexExpMass r * (1 + E * convexExpMass r * convexExpMass (r / 2))) *
      (K ^ 2 * g) ≤ K) (hsmall' : K ^ 2 * g ≤ K)
    (Q : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hOld : TransferInduction μ Q b r K g a)
    (hQ : ∀ x y, Differentiable ℝ (fun φ => Q φ x y))
    (hExp : ∀ u : TorusSite N, Integrable (fun φ => exp |φ u|) μ ∧ ∫ φ, exp |φ u| ∂μ ≤ E) :
    (∀ φ x y, |Q φ x y| ≤ (3 * K) * envGrowth (r / 4) 1 ![x, y] φ) ∧
    ∀ φ u x y, |sitePartial u (fun w => Q w x y) φ| ≤
      (3 * K) * envGrowth (r / 4) 1 ![u, x, y] φ := by
  have hn {k : ℕ} (xs : Fin k → TorusSite N) (φ : TorusField N) :
      0 ≤ envGrowth (r / 4) 1 xs φ := by
    simp only [envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have hh := (metric_induction_fine_size hr hK hg hE hsmall Q hOld hQ hExp).1
  refine ⟨fun φ x y => (hh φ x y).trans (mul_le_mul_of_nonneg_right (by linarith only [hK])
    (hn _ _)), ?_⟩
  intro φ u x y
  have he := envGrowth_antitone_rate (r := r / 4) (r' := r)
    (by linarith only [hr]) (w := 1) (fun _ => by simp)
    (![u, x, y] : Fin 3 → TorusSite N) (fun w => φ w / 2)
  have he' : envGrowth (r / 4) 1 (![u, x, y] : Fin 3 → TorusSite N) (fun w => φ w / 2) ≤
      envGrowth (r / 4) 1 ![u, x, y] φ := by
    simp only [envGrowth, Pi.one_apply, one_mul]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (exp_nonneg _)
    apply exp_le_exp.mpr
    apply add_le_add_right
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [abs_nonneg (φ q)]
  exact (hOld.partial_bound φ u x y).trans (mul_le_mul
    (hsmall'.trans (by linarith only [hK])) (he.trans he')
    (by simp only [envGrowth, Pi.one_apply, one_mul]; positivity) (by positivity))

end Phi44.Proofs
