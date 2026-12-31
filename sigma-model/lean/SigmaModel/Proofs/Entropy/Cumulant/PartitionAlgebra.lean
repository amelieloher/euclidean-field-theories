module

public import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
public import SigmaModel.Proofs.Bg.Gauss2.Wick.PartitionSum

/-!
# Partition cumulant algebra
P2:L5251–5254, L5362–5368. Factorization, scaling and bounds for the
moment partition polynomial of Paper 1.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg.Cumulants SigmaModel.Bg.WickPairings

namespace SigmaModel.EntropyCumulant

/-- Factorization of subset moments forces a mixed subset cumulant to vanish. -/
theorem subsetCumulant_split {ι R : Type*} [DecidableEq ι] [RCLike R]
    (M : Finset ι → R) (A s : Finset ι) (hM : M ∅ = 1)
    (h : ∀ B ⊆ s, M B = M (B ∩ A) * M (B \ A))
    (hA : ¬ s ⊆ A) (hB : ¬ Disjoint s A) :
    subsetCumulant M s = 0 := by
  classical
  let K (B : Finset ι) :=
    (if B ⊆ A then subsetCumulant M B else 0) +
    (if Disjoint B A then subsetCumulant M B else 0)
  have hK (B : Finset ι) (hBs : B ⊆ s) : partitionSum K B = M B := by
    rw [h B hBs, ← sum_partition_subsetCumulant M (B ∩ A) hM,
      ← sum_partition_subsetCumulant M (B \ A) hM]
    change partitionSum K B = partitionSum (subsetCumulant M) (B ∩ A) *
      partitionSum (subsetCumulant M) (B \ A)
    have he : B \ (B ∩ A) = B \ A := by ext i; simp
    rw [← he, ← partitionSum_split (subsetCumulant M) (subsetCumulant M)
      (s := B) (t := B ∩ A) inter_subset_left]
    rw [he]
    apply partitionSum_congr
    intro C hC _
    have e₁ : (C ⊆ A) ↔ C ⊆ B ∩ A := by
      simp [subset_inter_iff, hC]
    have e₂ : Disjoint C A ↔ C ⊆ B \ A := by
      rw [subset_sdiff, and_iff_right hC]
    simp only [K, e₁, e₂]
  have hs : s.Nonempty := by
    by_contra! hn
    exact hA (hn ▸ empty_subset A)
  rw [subsetCumulant_unique M K s hs hM hK]
  simp [K, hA, hB]


theorem cumulant_moments {Ω R : Type*} [MeasurableSpace Ω] [RCLike R]
    (μ : Measure Ω) (Y : Ω → R) (n : ℕ) :
    Bg.jointCumulant μ (fun _ : Fin n => Y) =
      subsetCumulant (fun B : Finset (Fin n) => ∫ x, Y x ^ B.card ∂μ) univ := by
  simp only [Bg.jointCumulant, subsetCumulant, prod_const]

/-- Scalar multiplication of the common variable multiplies a cumulant by
the corresponding power of the scalar. -/
theorem cumulant_scale {Ω R : Type*} [MeasurableSpace Ω] [RCLike R]
    (μ : Measure Ω) (Y : Ω → R) (n : ℕ) (c : R) :
    Bg.jointCumulant μ (fun _ : Fin n => fun x => c * Y x) =
      c ^ n * Bg.jointCumulant μ (fun _ : Fin n => Y) := by
  simp only [Bg.jointCumulant, prod_const, mul_pow, integral_const_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro P _
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, P.sum_card_parts, card_univ, Fintype.card_fin]
  ring

/-- A bound for the partition polynomial when each moment has norm at most D. -/
noncomputable def partitionBudget (n : ℕ) (D : ℝ) : ℝ :=
  ∑ P : Finpartition (univ : Finset (Fin n)),
    |(-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ)| *
      D ^ P.parts.card

theorem partitionBudget_nonneg (n : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ partitionBudget n D := by
  unfold partitionBudget
  positivity

theorem subsetCumulant_bound (n : ℕ) (M : Finset (Fin n) → ℝ) {D : ℝ}
    (hM : ∀ B, |M B| ≤ D) :
    |subsetCumulant M univ| ≤ partitionBudget n D := by
  unfold subsetCumulant partitionBudget
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P _ => ?_)
  rw [abs_mul, abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun B _ => hM B)

end SigmaModel.EntropyCumulant
