module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.OneStep.Adjoint

/-! Rearranging the truncated polynomial and bounding its averaged remainder. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.OneStep

public theorem finite_majorant (n : ℕ) (f : ℕ → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m ≤ n, f m ≤ B := by
  let B := 1 + ∑ m ∈ Finset.range (n+1), |f m|
  refine ⟨B, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro m hm
  exact (le_abs_self _).trans ((Finset.single_le_sum (s := Finset.range (n+1)) (f := fun j => |f j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one))

public theorem finite_positive_minorant (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ B : ℝ, 0 < B ∧ ∀ m ≤ n, B ≤ f m := by
  obtain ⟨A,hA,hmajor⟩ := finite_majorant n (fun n => (f n)⁻¹)
  have ha : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A⁻¹, inv_pos.mpr ha, ?_⟩
  intro m hm
  have hh := inv_le_inv₀ ha (inv_pos.mpr (hf m)) |>.2 (hmajor m hm)
  simpa only [inv_inv] using hh

public theorem coefficient_sum_reorder (J : ℕ) (u : ℝ) (b : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hb : ∀ q a, a ≤ J → q ≤ J → a < q → b q a = 0) :
    (∑ a ∈ Finset.range (J+1), u^a * (∑ q : Fin (a+1), b q a * g q)) =
      ∑ q ∈ Finset.range (J+1), (∑ a ∈ Finset.range (J+1), u^a * b q a) * g q := by
  classical
  calc
    _ = ∑ a ∈ Finset.range (J+1), ∑ q ∈ Finset.range (J+1), u^a * (b q a * g q) := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      rw [Fin.sum_univ_eq_sum_range (fun q : ℕ => b q a * g q), Finset.mul_sum]
      have hsubset : Finset.range (a+1) ⊆ Finset.range (J+1) :=
        fun _ hx => Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le (Nat.succ_le_succ ha'))
      apply Finset.sum_subset hsubset
      intro q hq hqa
      have hq' := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
      have hqa' := not_lt.mp (fun h => hqa (Finset.mem_range.mpr h))
      rw [hb q a ha' hq' (by omega), zero_mul, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      simp only [Finset.sum_mul, mul_assoc]

public theorem coefficient_error_sum (J : ℕ) (γ p g : ℕ → ℝ) {B R : ℝ}
    (hγ : ∀ q ≤ J, |γ q-p q| ≤ B) (hg : ∀ q ≤ J, |g q| ≤ R) :
    |(∑ q ∈ Finset.range (J+1), γ q*g q) -
      ∑ q ∈ Finset.range (J+1), p q*g q| ≤ (J+1)*B*R := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Finset.range (J+1), B*R := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hγ q hq') (hg q hq') (abs_nonneg _) ((abs_nonneg _).trans (hγ q hq'))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

public theorem integrateSigned_sub_sum {m : ℕ} (ν : PositionMeasures m) (J : ℕ)
    (g : ℕ → PositionMeasures m) (u : ℝ) (f : (Fin m → Plane) → ℝ)
    (hf : Measurable f) {B : ℝ} (hB : ∀ X, |f X| ≤ B) :
    integrateSigned (ν - ∑ a ∈ Finset.range (J+1), u^a • g a) f =
      integrateSigned ν f - ∑ a ∈ Finset.range (J+1), u^a * integrateSigned (g a) f := by
  unfold integrateSigned
  rw [VectorMeasure.integral_sub_vectorMeasure (signedIntegrable_bdd _ hf hB)
    (signedIntegrable_bdd _ hf hB),
    VectorMeasure.integral_finsetSum_vectorMeasure
      (fun a _ => signedIntegrable_bdd (u^a • g a) hf hB)]
  simp only [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]

end KPZ.OneStep
