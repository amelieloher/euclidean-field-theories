module

public import SigmaModel.Defs.Lift.Gaussian

/-! Polynomial covariance range and local agreement in LiftUncutRange, L3950. -/

public section

open scoped Matrix
namespace SigmaModel.LiftRange

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix

omit [DecidableEq I] in
/-- Matrix multiplication adds the radii of nonzero entries. -/
theorem mul_range (ρ : I → ℝ) {a b : ℝ} {A B : Matrix I I ℝ}
    (hA : ∀ i j, a < |ρ i - ρ j| → A i j = 0)
    (hB : ∀ i j, b < |ρ i - ρ j| → B i j = 0)
    (i j : I) (h : a + b < |ρ i - ρ j|) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a < |ρ i - ρ k|
  · rw [hA i k hk, zero_mul]
  · have ht : |ρ i - ρ j| ≤ |ρ i - ρ k| + |ρ k - ρ j| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (ρ i - ρ k) (ρ k - ρ j)
    rw [hB k j (by linarith [le_of_not_gt hk]), mul_zero]

private theorem pow_range (ρ : I → ℝ) {R : ℝ} {A : Matrix I I ℝ}
    (hA : ∀ i j, R < |ρ i - ρ j| → A i j = 0) :
    ∀ k : ℕ, ∀ i j, (k : ℝ) * R < |ρ i - ρ j| → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    simp at h
  | succ k ih =>
    intro i j h
    rw [pow_succ]
    apply mul_range ρ ih hA
    push_cast at h
    linarith

private theorem pow_agree (ρ : I → ℝ) {R cap : ℝ} (hR : 0 ≤ R)
    {A B : Matrix I I ℝ} (hA : ∀ i j, R < |ρ i - ρ j| → A i j = 0)
    (he : ∀ i j, ρ i ≤ cap → A i j = B i j) :
    ∀ k : ℕ, ∀ i j, ρ i + (k : ℝ) * R ≤ cap → (A ^ k) i j = (B ^ k) i j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro i j hi
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    have hi' : ρ i + (k : ℝ) * R ≤ cap := by push_cast at hi; linarith
    rw [← ih i t hi']
    by_cases ht : (k : ℝ) * R < |ρ i - ρ t|
    · rw [pow_range ρ hA k i t ht, zero_mul, zero_mul]
    · have hb := (abs_le.mp (le_of_not_gt ht)).1
      rw [he t j (by push_cast at hi; linarith)]

private theorem root_range (ρ : I → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {H : Matrix I I ℝ} (hH : ∀ i j, R < |ρ i - ρ j| → H i j = 0)
    (C : ℝ) (N : ℕ) (i j : I) (h : (N : ℝ) * R < |ρ i - ρ j|) :
    Bg.invSqrtMatrix C N H i j = 0 := by
  have hA (i j : I) (hij : R < |ρ i - ρ j|) :
      (1 - C⁻¹ • H) i j = 0 := by
    have hne : i ≠ j := by rintro rfl; simp at hij; linarith
    simp [Matrix.one_apply_ne hne, hH i j hij]
  unfold Bg.invSqrtMatrix
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp [pow_range ρ hA k i j ((mul_le_mul_of_nonneg_right hkn hR).trans_lt h)]

private theorem root_agree (ρ : I → ℝ) {R cap : ℝ} (hR : 0 ≤ R)
    {H K : Matrix I I ℝ} (hH : ∀ i j, R < |ρ i - ρ j| → H i j = 0)
    (he : ∀ i j, ρ i ≤ cap → H i j = K i j)
    (C : ℝ) (N : ℕ) (i j : I) (h : ρ i + (N : ℝ) * R ≤ cap) :
    Bg.invSqrtMatrix C N H i j = Bg.invSqrtMatrix C N K i j := by
  have hA (i j : I) (hij : R < |ρ i - ρ j|) :
      (1 - C⁻¹ • H) i j = 0 := by
    have hne : i ≠ j := by rintro rfl; simp at hij; linarith
    simp [Matrix.one_apply_ne hne, hH i j hij]
  have hAB (i j : I) (hi : ρ i ≤ cap) :
      (1 - C⁻¹ • H) i j = (1 - C⁻¹ • K) i j := by simp [he i j hi]
  unfold Bg.invSqrtMatrix
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [pow_agree ρ hR hA hAB k i j (by linarith [mul_le_mul_of_nonneg_right hkn hR])]

/-- The polynomial covariance has twice the root polynomial's radius. -/
theorem cov_range (ρ : I → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {H : Matrix I I ℝ} (hH : ∀ i j, R < |ρ i - ρ j| → H i j = 0)
    (s C : ℝ) (i j : I) (h : 2 * (⌈s ^ 2⌉₊ : ℝ) * R < |ρ i - ρ j|) :
    liftGaussianCov s C H i j = 0 := by
  unfold liftGaussianCov
  exact mul_range ρ (root_range ρ hR hH C _) (root_range ρ hR hH C _) i j (by linarith)

/-- All rows of the covariance inside the common patch, with the polynomial path radius
reserved, agree. -/
theorem cov_agree (ρ : I → ℝ) {R cap : ℝ} (hR : 0 ≤ R)
    {H K : Matrix I I ℝ} (hH : ∀ i j, R < |ρ i - ρ j| → H i j = 0)
    (he : ∀ i j, ρ i ≤ cap → H i j = K i j)
    (s C : ℝ) (i j : I) (h : ρ i + 2 * (⌈s ^ 2⌉₊ : ℝ) * R ≤ cap) :
    liftGaussianCov s C H i j = liftGaussianCov s C K i j := by
  unfold liftGaussianCov
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hN : 0 ≤ (⌈s ^ 2⌉₊ : ℝ) * R := by positivity
  rw [← root_agree ρ hR hH he C _ i k (by linarith)]
  by_cases hk : (⌈s ^ 2⌉₊ : ℝ) * R < |ρ i - ρ k|
  · rw [root_range ρ hR hH C _ i k hk, zero_mul, zero_mul]
  · have hk' := (abs_le.mp (le_of_not_gt hk)).1
    rw [root_agree ρ hR hH he C _ k j (by linarith)]

end SigmaModel.LiftRange
