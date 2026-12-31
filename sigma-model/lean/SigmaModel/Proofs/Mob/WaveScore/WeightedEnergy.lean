module

public import SigmaModel.Proofs.Mob.WaveScore.EdgeWeights

/-! Weighted site-energy sum for MobWaveScore, L5593–L5596. -/

public section

namespace SigmaModel.MobWaveScore

/-- A symmetric edge weight distributes the arithmetic mean of endpoint energies
to the row sums. -/
theorem symmetric_energy_sum {I : Type*} [Fintype I] (c : I → I → ℝ) (e : I → ℝ)
    (hc : ∀ x y, c x y = c y x) :
    (∑ x, ∑ y, c x y * ((e x + e y)/2))/2 =
      ∑ x, ((∑ y, c x y)/2) * e x := by
  have h : (∑ x, ∑ y, c x y * e y) = ∑ x, ∑ y, c x y * e x := by
    rw [Finset.sum_comm]
    simp_rw [hc _]
  calc
    _ = ((∑ x, ∑ y, c x y * e x) + (∑ x, ∑ y, c x y * e y))/4 := by
      simp only [mul_div_assoc, Finset.sum_div]
      ring_nf
      simp only [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ x, ∑ y, c x y * e x)/2 := by rw [h]; ring
    _ = _ := by simp only [Finset.sum_mul, div_mul_eq_mul_div, Finset.sum_div]

/-- Bound a weighted sum with an exceptional set using the total and exceptional energies. -/
theorem weighted_energy_le {I : Type*} [Fintype I] (w e : I → ℝ)
    (P : I → Prop) [DecidablePred P] {a b : ℝ}
    (ha : 0 ≤ a) (he : ∀ x, 0 ≤ e x)
    (hw : ∀ x, w x ≤ b) (hbulk : ∀ x, ¬ P x → w x ≤ a) :
    ∑ x, w x * e x ≤
      a * (∑ x, e x) + b * (∑ x ∈ Finset.univ.filter P, e x) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : P x
  · simp only [hx, ite_true]
    have h := mul_le_mul_of_nonneg_right (hw x) (he x)
    linarith [mul_nonneg ha (he x)]
  · simp only [hx, ite_false, add_zero]
    exact mul_le_mul_of_nonneg_right (hbulk x hx) (he x)

end SigmaModel.MobWaveScore
