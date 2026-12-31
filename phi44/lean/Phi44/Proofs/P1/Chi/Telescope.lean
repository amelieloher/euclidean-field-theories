module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Integrating along the moving stops

The endpoint differences between successive stops are retained in the
telescoping identity of paper lines 3012–3015. Each derivative is taken on
the full interval of terminal masses.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

private theorem chi_interval_deriv_integrable {F : ℝ → ℝ} {a b x : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hab : a < b) (hx : x ∈ Icc a b) :
    IntervalIntegrable (derivWithin F (Icc a b)) volume a x := by
  apply ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1
  exact ((hF.derivWithin (m := 0) (uniqueDiffOn_Icc hab) (by simp)).continuousOn).mono
    (Icc_subset_Icc le_rfl hx.2)

private theorem chi_interval_deriv_eq {F : ℝ → ℝ} {a b x : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hx : x ∈ Icc a b) :
    ∫ t in a..x, derivWithin F (Icc a b) t = F x - F a := by
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  rw [← intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc (hF.mono hsub) hx.1]
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  apply integral_congr_ae
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)),
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Error made by replacing the derivative of one stop by a constant over
part of its terminal-mass interval. -/
public theorem chi_stop_increment_error {F : ℝ → ℝ} {a b x v E : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hab : a < b) (hx : x ∈ Icc a b)
    (hE : ∀ t ∈ Icc a b, |derivWithin F (Icc a b) t - v| ≤ E) :
    |F x - F a - (x - a) * v| ≤ E * (x - a) := by
  have hI := chi_interval_deriv_integrable hF hab hx
  have hv : (∫ _ in a..x, v) = (x - a) * v := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← chi_interval_deriv_eq hF hx, ← hv,
    ← intervalIntegral.integral_sub hI intervalIntegrable_const, ← Real.norm_eq_abs]
  rw [← abs_of_nonneg (sub_nonneg.mpr hx.1)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := x) (C := E) (f := fun t => derivWithin F (Icc a b) t - v) ?_
  intro t ht
  rw [uIoc_of_le hx.1] at ht
  simpa only [Real.norm_eq_abs] using hE t ⟨ht.1.le, ht.2.trans hx.2⟩

private theorem chi_endpoints_telescope (F : ℕ → ℝ → ℝ) (a b x : ℝ) (n k : ℕ) :
    F n x - F (n + k + 1) b =
      (F n x - F n a) +
        (∑ j ∈ Finset.range k, (F (n + j + 1) b - F (n + j + 1) a)) +
        ∑ j ∈ Finset.range (k + 1), (F (n + j) a - F (n + j + 1) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := k + 1)]
    simp only [← Nat.add_assoc]
    linarith only [ih]

/-- Error bound for the telescope with arbitrary constant approximations to
the derivatives and absolute bounds for the endpoint jumps. -/
public theorem chi_stop_telescope_error (F : ℕ → ℝ → ℝ) {a b x : ℝ} (n k : ℕ)
    (v E J : ℕ → ℝ) (hF : ∀ j ∈ Finset.Icc n (n + k), ContDiffOn ℝ 1 (F j) (Icc a b))
    (hab : a < b) (hx : x ∈ Icc a b)
    (hE : ∀ j ∈ Finset.Icc n (n + k), ∀ t ∈ Icc a b, |derivWithin (F j) (Icc a b) t - v j| ≤ E j)
    (hJ : ∀ j ≤ k, |F (n + j) a - F (n + j + 1) b| ≤ J (n + j)) :
    |F n x - F (n + k + 1) b -
        ((x - a) * v n + (b - a) * ∑ j ∈ Finset.range k, v (n + j + 1))| ≤
      E n * (x - a) + ((b - a) * ∑ j ∈ Finset.range k, E (n + j + 1)) +
        ∑ j ∈ Finset.range (k + 1), J (n + j) := by
  let D (j : ℕ) := F (n + j + 1) b - F (n + j + 1) a - (b - a) * v (n + j + 1)
  let G (j : ℕ) := F (n + j) a - F (n + j + 1) b
  have he : F n x - F (n + k + 1) b -
        ((x - a) * v n + (b - a) * ∑ j ∈ Finset.range k, v (n + j + 1)) =
      (F n x - F n a - (x - a) * v n) + (∑ j ∈ Finset.range k, D j) +
        ∑ j ∈ Finset.range (k + 1), G j := by
    rw [chi_endpoints_telescope F a b x n k]
    simp only [D, G, Finset.sum_sub_distrib, Finset.mul_sum]
    abel
  rw [he]
  have hD : |∑ j ∈ Finset.range k, D j| ≤ (b - a) * ∑ j ∈ Finset.range k, E (n + j + 1) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjk := Finset.mem_range.mp hj
    have hj' : n + j + 1 ∈ Finset.Icc n (n + k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [mul_comm]
    exact chi_stop_increment_error (hF _ hj') hab ⟨hab.le, le_rfl⟩ (hE _ hj')
  have hG : |∑ j ∈ Finset.range (k + 1), G j| ≤ ∑ j ∈ Finset.range (k + 1), J (n + j) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => hJ j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hn : n ∈ Finset.Icc n (n + k) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (chi_stop_increment_error (hF n hn) hab hx (hE n hn)) hD)) hG)

end Phi44.Proofs
