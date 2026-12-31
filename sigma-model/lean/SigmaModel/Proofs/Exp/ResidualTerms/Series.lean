module

public import SigmaModel.Proofs.Exp.ResidualTerms.MatrixBudget

/-!
# Summing the residual-walk coefficients (L1604, L1616–L1628)

Finite support extraction commutes with absolutely convergent series.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical

variable {I : Type*} [DecidableEq I] {J : Type*}

/-- Support extraction is a finite linear operation. -/
theorem coefficient_tsum (f : J → Finset I → ℝ) (P : Finset I)
    (hf : ∀ R, Summable fun j => f j R) :
    coefficient (fun R => ∑' j, f j R) P = ∑' j, coefficient (f j) P := by
  unfold coefficient
  simp_rw [← tsum_mul_left]
  exact (Summable.tsum_finsetSum (fun R _ => (hf R).mul_left _)).symm

theorem summable_coefficient (f : J → Finset I → ℝ) (P : Finset I)
    (hf : ∀ R, Summable fun j => f j R) :
    Summable fun j => coefficient (f j) P := by
  unfold coefficient
  exact summable_sum (s := P.powerset) fun R _ => (hf R).mul_left _

variable [Fintype I]

theorem summable_mass (q : ℝ) (f : J → Finset I → ℝ) (hf : ∀ R, Summable fun j => f j R) :
    Summable (fun j => mass q (f j)) := by
  unfold mass
  exact summable_sum (s := Finset.univ) fun P _ => ((summable_coefficient f P hf).abs).mul_left _

theorem mass_tsum (q : ℝ) (hq : 0 ≤ q) (f : J → Finset I → ℝ)
    (hf : ∀ R, Summable fun j => f j R) :
    mass q (fun R => ∑' j, f j R) ≤ ∑' j, mass q (f j) := by
  unfold mass
  simp only [coefficient_tsum f _ hf]
  rw [Summable.tsum_finsetSum (fun P _ =>
    ((summable_coefficient f P hf).abs).mul_left _)]
  apply Finset.sum_le_sum
  intro P _
  rw [tsum_mul_left]
  have ha : |∑' j, coefficient (f j) P| ≤ ∑' j, |coefficient (f j) P| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (summable_coefficient f P hf).norm
  exact mul_le_mul_of_nonneg_left ha (by positivity)

/-- Evaluation on any set is bounded by the weighted absolute mass. -/
theorem abs_evaluation_le_mass (q : ℝ) (hq : 1 ≤ q) (f : Finset I → ℝ) (R : Finset I) :
    |f R| ≤ mass q f := by
  rw [← evaluate_coefficient f R]
  unfold evaluate mass
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun P => q ^ P.card * |coefficient f P|) ?_).trans ?_
  · intro P _
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hq)
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro P _ _
    positivity

variable {S : Type*} [Fintype S]

/-- Absolute convergence follows from the row budget, and the infinite sum keeps that budget. -/
theorem RowBound.tsum {q : ℝ} (hq : 1 ≤ q) (F : J → Finset I → Matrix S S ℝ)
    (b : J → ℝ) (hb : Summable b) (hF : ∀ j, RowBound q (F j) (b j)) :
    (∀ R i k, Summable fun j => F j R i k) ∧
      RowBound q (fun R i k => ∑' j, F j R i k) (∑' j, b j) := by
  have hbound (R : Finset I) (i k : S) (j : J) : |F j R i k| ≤ b j :=
    (abs_evaluation_le_mass q hq (fun R => F j R i k) R).trans
      ((Finset.single_le_sum (f := fun l => mass q (fun R => F j R i l))
        (fun l _ => mass_nonneg _ (zero_le_one.trans hq) _) (Finset.mem_univ k)).trans (hF j i))
  have hf (R : Finset I) (i k : S) : Summable fun j => F j R i k :=
    Summable.of_norm_bounded hb (fun j => by simpa only [Real.norm_eq_abs] using hbound R i k j)
  refine ⟨hf, fun i => ?_⟩
  calc
    _ ≤ ∑ k, ∑' j, mass q (fun R => F j R i k) :=
      Finset.sum_le_sum fun k _ => mass_tsum q (zero_le_one.trans hq) _ (fun R => hf R i k)
    _ = ∑' j, ∑ k, mass q (fun R => F j R i k) :=
      (Summable.tsum_finsetSum (fun k _ => summable_mass q _ (fun R => hf R i k))).symm
    _ ≤ _ := Summable.tsum_le_tsum (fun j => hF j i)
      (summable_sum (s := Finset.univ) (fun k _ => summable_mass q _ (fun R => hf R i k))) hb

end SigmaModel.ResidualWalks
