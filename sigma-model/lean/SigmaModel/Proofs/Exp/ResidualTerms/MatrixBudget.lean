module

public import SigmaModel.Proofs.Exp.ResidualTerms.Grouping

/-!
# Matrix coefficient budgets for residual walks (L1616–L1629)

The support weight is paid at every elementary link before the matrix products.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- A bound on the sum of support coefficients in each matrix row. -/
def RowBound (q : ℝ) (F : Finset I → Matrix J J ℝ) (B : ℝ) : Prop :=
  ∀ i, ∑ j, mass q (fun R => F R i j) ≤ B

theorem RowBound.mono {q B B' : ℝ} {F : Finset I → Matrix J J ℝ}
    (h : RowBound q F B) (hle : B ≤ B') : RowBound q F B' :=
  fun i => (h i).trans hle

theorem RowBound.add {q a b : ℝ} {F G : Finset I → Matrix J J ℝ}
    (hq : 0 ≤ q) (hf : RowBound q F a) (hg : RowBound q G b) :
    RowBound q (fun R => F R + G R) (a + b) := by
  intro i
  refine (Finset.sum_le_sum (fun j _ => mass_add q hq (fun R => F R i j)
    (fun R => G R i j))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (hf i) (hg i)

theorem RowBound.smul {q a b : ℝ} {F : Finset I → Matrix J J ℝ}
    (hf : RowBound q F a) :
    RowBound q (fun R => b • F R) (|b| * a) := by
  intro i
  simp only [Matrix.smul_apply, smul_eq_mul, mass_smul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

theorem RowBound.mul {q a b : ℝ} {F G : Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hf : RowBound q F a) (hg : RowBound q G b) :
    RowBound q (fun R => F R * G R) (a * b) := by
  intro i
  calc
    _ ≤ ∑ j, ∑ k, mass q (fun R => F R i k * G R k j) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Matrix.mul_apply]
      exact mass_sum q (zero_le_one.trans hq) _ _
    _ ≤ ∑ j, ∑ k, mass q (fun R => F R i k) * mass q (fun R => G R k j) := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => mass_mul q hq _ _
    _ = ∑ k, mass q (fun R => F R i k) * ∑ j, mass q (fun R => G R k j) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ k, mass q (fun R => F R i k) * b := by
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hg k) (mass_nonneg _ (zero_le_one.trans hq) _)
    _ = _ * b := by rw [Finset.sum_mul]
    _ ≤ a * b := by
      apply mul_le_mul_of_nonneg_right (hf i)
      exact (Finset.sum_nonneg fun j _ => mass_nonneg _ (zero_le_one.trans hq) _).trans (hg i)

variable [DecidableEq J]

theorem RowBound.one (q : ℝ) :
    RowBound (I := I) (J := J) q (fun _ => 1) 1 := by
  intro i
  have h (j : J) : mass (I := I) q (fun _ => (1 : Matrix J J ℝ) i j) =
      |(1 : Matrix J J ℝ) i j| := by
    simpa using mass_mask q ((1 : Matrix J J ℝ) i j) (∅ : Finset I)
  simp_rw [h, Matrix.one_apply]
  have he (j : J) : |if i = j then (1 : ℝ) else 0| = if j = i then 1 else 0 := by
    by_cases hij : j = i
    · subst j; simp
    · simp [hij, Ne.symm hij]
  simp_rw [he]
  simp

theorem RowBound.pow {q a : ℝ} {F : Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hf : RowBound q F a) (k : ℕ) :
    RowBound q (fun R => F R ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using RowBound.one (I := I) (J := J) q
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hq hf

/-- Pad an entry by zero whenever its endpoints are absent. -/
noncomputable def masked (block : J → I) (A : Matrix J J ℝ) (R : Finset I) :
    Matrix J J ℝ :=
  fun i j => if {block i, block j} ⊆ R then A i j else 0

omit [DecidableEq J] in
/-- Each elementary link touches at most two blocks. -/
theorem rowBound_masked {q B : ℝ} (hq : 1 ≤ q) (block : J → I) (A : Matrix J J ℝ)
    (hA : ∀ i, ∑ j, |A i j| ≤ B) :
    RowBound q (masked block A) (q ^ 2 * B) := by
  intro i
  simp only [masked, mass_mask]
  calc
    _ ≤ ∑ j, q ^ 2 * |A i j| := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply pow_le_pow_right₀ hq
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hA i) (by positivity)

end SigmaModel.ResidualWalks
