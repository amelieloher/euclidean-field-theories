module

public import SigmaModel.Statements.Spin.Harmonic
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Finite rows for SpinLinear.Stmt

Truncation, restoration of the original mass, and the first absolute moment at L3389–L3393.
-/

public section

namespace SigmaModel.SpinLinearBounds

noncomputable section

private def truncateRow {S : Finset Lattice} (o' : S) (r : ℝ) (p : Lattice → ℝ) (y : S) : ℝ :=
  if euclNorm (y.1 - o'.1) ≤ r / 10 then p y.1 else 0

private theorem truncate_weighted {S : Finset Lattice} (o' : S) {a r B : ℝ}
    {p : Lattice → ℝ} (hp : StarLe a o'.1 p B) :
    ∑ y : S, (1 + euclNorm (y.1 - o'.1)) ^ 3 *
      Real.exp (a * euclNorm (y.1 - o'.1)) * |truncateRow o' r p y| ≤ B := by
  calc
    _ ≤ ∑ y : S, (1 + euclNorm (y.1 - o'.1)) ^ 3 *
        Real.exp (a * euclNorm (y.1 - o'.1)) * |p y.1| := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (by
        have := ObsTorus.euclNorm_nonneg (y.1 - o'.1)
        positivity)
      unfold truncateRow
      split <;> simp
    _ ≤ B := by
      let w (x : Lattice) := (1 + euclNorm (x - o'.1)) ^ 3 *
        Real.exp (a * euclNorm (x - o'.1)) * |p x|
      change (∑ y : S, w y.1) ≤ B
      rw [← Finset.sum_subtype S (fun _ => Iff.rfl) w]
      exact hp S

end

private theorem truncate_abs {S : Finset Lattice} (o' : S) {a r B : ℝ} {p : Lattice → ℝ}
    (ha : 0 < a) (hp : StarLe a o'.1 p B) :
    ∑ y : S, |truncateRow o' r p y| ≤ B := by
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (truncate_weighted (r := r) o' hp)
  have hd := ObsTorus.euclNorm_nonneg (y.1 - o'.1)
  have hc : 1 ≤ (1 + euclNorm (y.1 - o'.1)) ^ 3 :=
    one_le_pow₀ (by linarith)
  have he := Real.one_le_exp (mul_nonneg ha.le hd)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hc he)

/-- Restoring mass makes the new row sum exactly to the original sum. -/
theorem sharp_mass {S : Finset Lattice} (o' : S) (r : ℝ) {p : Lattice → ℝ}
    (hp : HasSum p 1) : ∑ y : S, spinSharp o' r p y = 1 := by
  classical
  simp only [spinSharp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hp.tsum_eq]
  ring

/-- Restoring mass costs at most the original mass plus the absolute mass of the truncation. -/
theorem sharp_abs {S : Finset Lattice} (o' : S) {a r B : ℝ} {p : Lattice → ℝ}
    (ha : 0 < a) (hp : StarLe a o'.1 p B) (hm : HasSum p 1) :
    ∑ y : S, |spinSharp o' r p y| ≤ 1 + 2 * B := by
  classical
  have ht : (∑ y : S, |truncateRow o' r p y|) ≤ B := truncate_abs o' ha hp
  have hs : |∑ y : S, truncateRow o' r p y| ≤ B := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans ht
  calc
    _ ≤ (∑ y : S, |truncateRow o' r p y|) +
        |1 - ∑ y : S, truncateRow o' r p y| := by
      unfold spinSharp
      change (∑ y : S, |truncateRow o' r p y +
        if y = o' then (∑' z, p z) - ∑ z, truncateRow o' r p z else 0|) ≤ _
      simp_rw [hm.tsum_eq]
      refine le_trans (Finset.sum_le_sum fun y _ => abs_add_le _ _) ?_
      simp only [Finset.sum_add_distrib, apply_ite abs, abs_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, le_refl]
    _ ≤ 1 + 2 * B := by
      have hh := abs_sub_le (1 : ℝ) 0 (∑ y : S, truncateRow o' r p y)
      rw [sub_zero, abs_one, zero_sub, abs_neg] at hh
      linarith

theorem sharp_pointwise {S : Finset Lattice} (o' : S) {a r B : ℝ} {p : Lattice → ℝ}
    (hp : StarLe a o'.1 p B) (hB : 0 < B) (y : S) (hy : y ≠ o') :
    |spinSharp o' r p y| ≤ B * Real.exp (-a * euclNorm (y.1 - o'.1)) := by
  have hd := ObsTorus.euclNorm_nonneg (y.1 - o'.1)
  have hc : 1 ≤ (1 + euclNorm (y.1 - o'.1)) ^ 3 :=
    one_le_pow₀ (by linarith)
  have hh := hp {y.1}
  rw [Finset.sum_singleton] at hh
  have hle : Real.exp (a * euclNorm (y.1 - o'.1)) * |p y.1| ≤ B := by
    refine le_trans (le_mul_of_one_le_left (by positivity) hc) ?_
    simpa only [mul_assoc] using hh
  have hexp : |p y.1| ≤ B * Real.exp (-a * euclNorm (y.1 - o'.1)) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hle
  simp only [spinSharp, hy, ite_false, add_zero]
  split
  · exact hexp
  · rw [abs_zero]
    positivity

theorem sharp_moment {S : Finset Lattice} (o' : S) {a r B : ℝ} {p : Lattice → ℝ}
    (ha : 0 < a) (hp : StarLe a o'.1 p B) :
    ∑ y : S, |spinSharp o' r p y| * euclNorm (y.1 - o'.1) ≤ B := by
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (truncate_weighted (r := r) o' hp)
  by_cases hy : y = o'
  · subst y
    have : euclNorm ((o' : Lattice) - o'.1) = 0 := by simp [euclNorm]
    rw [this, mul_zero]
    positivity
  · have hd := ObsTorus.euclNorm_nonneg (y.1 - o'.1)
    have hc : euclNorm (y.1 - o'.1) ≤ (1 + euclNorm (y.1 - o'.1)) ^ 3 := by
      nlinarith [sq_nonneg (euclNorm (y.1 - o'.1)),
        mul_nonneg hd (sq_nonneg (euclNorm (y.1 - o'.1)))]
    have he := Real.one_le_exp (mul_nonneg ha.le hd)
    have heq : spinSharp o' r p y = truncateRow o' r p y := by simp [spinSharp, truncateRow, hy]
    rw [heq, mul_comm |truncateRow o' r p y|]
    exact mul_le_mul_of_nonneg_right (hc.trans
      (le_mul_of_one_le_right (by positivity) he)) (abs_nonneg _)

end SigmaModel.SpinLinearBounds
