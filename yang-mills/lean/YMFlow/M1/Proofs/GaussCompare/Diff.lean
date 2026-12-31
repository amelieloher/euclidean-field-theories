module

public import YMFlow.M1.Proofs.GaussCompare.Moments
public import YMFlow.M1.Proofs.GaussCompare.Near
import YMFlow.Lib.Gaussian.Gaussian01

/-!
# Comparison of Gaussian moments (helper of GaussCompare, note:1053)

The moments `E ∏_{i ∈ s} x_{p i}` of orders at most four, for two covariances which are close:
`Near` (the Wick formula as sums of products of at most `|s|/2` covariances).
-/

public section

namespace YMFlow.M1.GaussCompare

open MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem near_card4 {B η : ℝ} {x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ : ℝ} (hB : 0 ≤ B)
    (h1 : Near B η 1 1 1 x₁ y₁) (h2 : Near B η 1 1 1 x₂ y₂) (h3 : Near B η 1 1 1 x₃ y₃)
    (h4 : Near B η 1 1 1 x₄ y₄) (h5 : Near B η 1 1 1 x₅ y₅) (h6 : Near B η 1 1 1 x₆ y₆) :
    Near B η 2 3 6 (x₁ * x₂ + x₃ * x₄ + x₅ * x₆) (y₁ * y₂ + y₃ * y₄ + y₅ * y₆) := by
  have a := h1.mul hB h2
  have b := h3.mul hB h4
  have c := h5.mul hB h6
  have := (a.add hB b).add hB c
  convert this using 2 <;> norm_num

/-- The moments of order at most four of two close covariances are close. -/
theorem mom_near (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S S' : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hS' : S'.PosSemidef) {l : ℕ} (hl : l ≤ 4) (p : Fin l → ι) {B η : ℝ}
    (hB : 1 ≤ B) (hη : 0 ≤ η) (hSB : ∀ i j, |S i j| ≤ B ∧ |S' i j| ≤ B)
    (hSη : ∀ i j, |S i j - S' i j| ≤ η) (s : Finset (Fin l)) :
    Near B η (s.card / 2) 3 6 (∫ x : EuclideanSpace ℝ ι, ∏ i ∈ s, x (p i) ∂(multivariateGaussian 0 S))
      (∫ x : EuclideanSpace ℝ ι, ∏ i ∈ s, x (p i) ∂(multivariateGaussian 0 S')) := by
  have hB0 : 0 ≤ B := by linarith
  have hcard : s.card ≤ 4 := (Finset.card_le_univ s).trans (by simpa using hl)
  have atom : ∀ i j : ι, Near B η 1 1 1 (S i j) (S' i j) := fun i j =>
    near_atom (hSB i j).1 (hSB i j).2 (hSη i j) hB0
  haveI : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) := inferInstance
  haveI : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) S') := inferInstance
  have hw : Near B η (s.card / 2) 3 6 0 0 := (near_zero).weaken (by norm_num) (by norm_num) hB0 hη
  interval_cases hc : s.card
  · have hs : s = ∅ := Finset.card_eq_zero.1 hc
    subst hs
    simpa using (near_one (B := B) (η := η)).weaken (a₁ := 3) (q₁ := 6) (by norm_num) (by norm_num) hB0 hη
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
    simp only [Finset.prod_singleton, Lib.Gaussian.integral_coord]
    exact hw
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
    simp only [Finset.prod_pair hij, Lib.Gaussian.integral_coord_mul hS, Lib.Gaussian.integral_coord_mul hS']
    exact (atom (p i) (p j)).weaken (by norm_num) (by norm_num) hB0 hη |>.mono hB hη (by norm_num)
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 hc
    simp only [Finset.prod_insert (by simp [hij, hik] : i ∉ ({j, k} : Finset (Fin l))),
      Finset.prod_pair hjk, ← mul_assoc, Lib.Gaussian.integral_coord_mul3 hM hS, Lib.Gaussian.integral_coord_mul3 hM hS']
    exact hw
  · have hl4 : l = 4 := by
      have := Finset.card_le_univ s
      simp only [Fintype.card_fin] at this
      omega
    subst hl4
    have hs : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hc)
    subst hs
    simp only [Fin.prod_univ_four, Lib.Gaussian.integral_coord_mul4 hM hS, Lib.Gaussian.integral_coord_mul4 hM hS']
    exact near_card4 hB0 (atom _ _) (atom _ _) (atom _ _) (atom _ _) (atom _ _) (atom _ _)

/-- The moments of `∏ (m_i + x_{p i})` of two close means and covariances are close (note:1053,
"changing the factors one at a time"). -/
theorem prod_shift_near (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S S' : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hS' : S'.PosSemidef) {l : ℕ} (hl : l ≤ 4) (p : Fin l → ι) {B η : ℝ}
    (hB : 1 ≤ B) (hη : 0 ≤ η) (hSB : ∀ i j, |S i j| ≤ B ∧ |S' i j| ≤ B)
    (hSη : ∀ i j, |S i j - S' i j| ≤ η) (m m' : Fin l → ℝ) (hm : ∀ i, |m i| ≤ B ∧ |m' i| ≤ B)
    (hmη : ∀ i, |m i - m' i| ≤ η) :
    Near B η l 48 288 (∫ x : EuclideanSpace ℝ ι, ∏ i, (m i + x (p i)) ∂(multivariateGaussian 0 S))
      (∫ x : EuclideanSpace ℝ ι, ∏ i, (m' i + x (p i)) ∂(multivariateGaussian 0 S')) := by
  have hB0 : 0 ≤ B := by linarith
  rw [integral_prod_shift hM hS, integral_prod_shift hM hS']
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin l)).powerset,
      Near B η l 3 18 ((∏ i ∈ t, m i) *
        ∫ x : EuclideanSpace ℝ ι, ∏ i ∈ Finset.univ \ t, x (p i) ∂(multivariateGaussian 0 S))
        ((∏ i ∈ t, m' i) *
        ∫ x : EuclideanSpace ℝ ι, ∏ i ∈ Finset.univ \ t, x (p i) ∂(multivariateGaussian 0 S')) := by
    intro t _
    have h1 := Near.prod_atoms t m m' hB0 fun i _ => near_atom (hm i).1 (hm i).2 (hmη i) hB0
    have h2 := mom_near hM hS hS' hl p hB hη hSB hSη (Finset.univ \ t)
    have h3 := h1.mul hB0 h2
    have hcard : t.card + (Finset.univ \ t).card = l := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ t
      simp only [Fintype.card_fin] at this
      omega
    have ht4 : (t.card : ℝ) ≤ 4 := by
      have := Finset.card_le_univ t
      simp only [Fintype.card_fin] at this
      exact_mod_cast this.trans hl
    refine (h3.mono hB hη (p₁ := l) (by omega)).weaken (by norm_num) ?_ hB0 hη
    nlinarith
  have := Near.sum (Finset.univ : Finset (Fin l)).powerset _ _ hterm hB0
  refine this.weaken ?_ ?_ hB0 hη
  all_goals
    have hc : ((Finset.univ : Finset (Fin l)).powerset.card : ℝ) ≤ 16 := by
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      have : 2 ^ l ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hl
      exact_mod_cast this
    nlinarith

end YMFlow.M1.GaussCompare
