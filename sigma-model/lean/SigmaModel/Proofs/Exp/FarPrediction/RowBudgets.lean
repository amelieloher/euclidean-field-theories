module

public import SigmaModel.Proofs.Exp.FarPrediction.CutTail

/-! Uniform absolute row budgets before and after truncation for `FarPrediction` (L1378–L1395). -/

public section

namespace SigmaModel.FarPrediction

/-- Absolute row convergence with a uniform bound. -/
@[expose] def RowBudget {I J : Type} (A : I → J → ℝ) (B : ℝ) : Prop :=
  ∀ x, Summable (fun y => |A x y|) ∧ (∑' y, |A x y|) ≤ B

theorem rowBudget_fold {I J I' J' : Type} (l : I' → I) (p : J → J')
    {A : I → J → ℝ} {B : ℝ} (hA : RowBudget A B) :
    RowBudget (foldKernel l p A) B := by
  intro x
  obtain ⟨hs, hb⟩ := hA (l x)
  have h := fold_moments p (v := fun _ => 1) (fun _ => zero_le_one) hs
    (by simpa only [mul_one] using hs)
  simp only [mul_one] at h
  exact ⟨h.1, h.2.trans hb⟩

theorem rowBudget_mono {I J : Type} {A D : I → J → ℝ} {B : ℝ}
    (hA : RowBudget A B) (hD : ∀ x y, |D x y| ≤ |A x y|) : RowBudget D B := by
  intro x
  have hs := (hA x).1.of_nonneg_of_le (fun _ => abs_nonneg _) (hD x)
  exact ⟨hs, (hs.tsum_le_tsum (hD x) (hA x).1).trans (hA x).2⟩

theorem rowBudget_of_exp {I J : Type} {A : I → J → ℝ} {d : I → J → ℝ}
    {a B : ℝ} (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (hA : ∀ x, Summable (fun y => Real.exp (a * d x y) * |A x y|) ∧
      (∑' y, Real.exp (a * d x y) * |A x y|) ≤ B) : RowBudget A B := by
  intro x
  have h (y : J) : |A x y| ≤ Real.exp (a * d x y) * |A x y| :=
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd x y)))
  have hs := (hA x).1.of_nonneg_of_le (fun _ => abs_nonneg _) h
  exact ⟨hs, (hs.tsum_le_tsum h (hA x).1).trans (hA x).2⟩

theorem cut_rowBudget {I J I' J' : Type} (l : I' → I) (p : J → J')
    {A : I → J → ℝ} {d : I → J → ℝ} {a B s : ℝ}
    (ha : 0 < a) (hd : ∀ x y, 0 ≤ d x y)
    (hA : ∀ x, Summable (fun y => Real.exp (a * d x y) * |A x y|) ∧
      (∑' y, Real.exp (a * d x y) * |A x y|) ≤ B)
    (keep : I → J → Prop) [DecidableRel keep]
    (ht : ∀ x y, ¬ keep x y → s ≤ d x y) :
    let D := foldKernel l p (fun x y => if keep x y then A x y else 0)
    RowBudget (foldKernel l p A) B ∧ RowBudget D B ∧
      RowBudget (fun x y => foldKernel l p A x y - D x y) (B * Real.exp (-a * s)) := by
  have hrow := rowBudget_of_exp ha.le hd hA
  refine ⟨rowBudget_fold l p hrow, rowBudget_fold l p (rowBudget_mono hrow ?_), ?_⟩
  · intro x y
    split_ifs <;> simp
  · intro x
    exact fold_discard p a s ha (A (l x)) (d (l x)) (hA (l x)).1 (hrow (l x)).1
      (hA (l x)).2 (keep (l x)) (ht (l x))

end SigmaModel.FarPrediction
