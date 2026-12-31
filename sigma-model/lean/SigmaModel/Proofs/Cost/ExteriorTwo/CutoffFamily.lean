module

public import SigmaModel.Proofs.Cost.ExteriorTwo.CutoffGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Uniform sums of the cutoffs and their bond differences (L4827–L4834). -/

public section

namespace SigmaModel.CostExteriorTwo

open FormCalc

variable {R u : ℕ} [NeZero R] {I : Type} [Fintype I]

@[expose] noncomputable def pairCutoff (ψ : I → Site R R → ℝ) (z : I × I)
    (l : Fin 2 → Site R R) : ℝ :=
  ψ z.1 (l 0) * ψ z.2 (l 1) + ψ z.2 (l 0) * ψ z.1 (l 1)

omit [NeZero R] [Fintype I] in
theorem pairCutoff_symm (ψ : I → Site R R → ℝ) (z : I × I)
    (σ : Equiv.Perm (Fin 2)) (l : Fin 2 → Site R R) :
    pairCutoff ψ z (l ∘ σ) = pairCutoff ψ z l := by
  have h₀ : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h₁ : σ 1 = 0 ∨ σ 1 = 1 := by omega
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact False.elim (by have := σ.injective (h₀.trans h₁.symm); omega)
  · simp [pairCutoff, h₀, h₁]
  · simp only [pairCutoff, Function.comp_apply, h₀, h₁]
    ring
  · exact False.elim (by have := σ.injective (h₀.trans h₁.symm); omega)

private theorem sum_pair_sq {P : Finset (I × I)} (f g : I → ℝ) :
    ∑ z ∈ P, (f z.1 * g z.2 + f z.2 * g z.1) ^ 2 ≤
      4 * (∑ i, f i ^ 2) * ∑ i, g i ^ 2 := by
  classical
  calc
    _ ≤ ∑ z ∈ (Finset.univ : Finset (I × I)), (f z.1 * g z.2 + f z.2 * g z.1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ z : I × I, 2 * ((f z.1 * g z.2) ^ 2 + (f z.2 * g z.1) ^ 2) :=
      Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (f z.1 * g z.2 - f z.2 * g z.1)]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h₁ : ∑ z : I × I, (f z.1 * g z.2) ^ 2 = (∑ i, f i ^ 2) * ∑ i, g i ^ 2 := by
        simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      have h₂ : ∑ z : I × I, (f z.2 * g z.1) ^ 2 = (∑ i, f i ^ 2) * ∑ i, g i ^ 2 := by
        simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h₁, h₂]
      ring

omit [NeZero R] in
theorem pairCutoff_sum_sq (ψ : I → Site R R → ℝ) (P : Finset (I × I))
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ x, ∑ i, ψ i x ^ 2 ≤ M) (l : Fin 2 → Site R R) :
    ∑ z ∈ P, pairCutoff ψ z l ^ 2 ≤ 4 * M ^ 2 := by
  refine (sum_pair_sq (P := P) (fun i => ψ i (l 0)) (fun i => ψ i (l 1))).trans ?_
  calc
    _ ≤ 4 * M * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left (h (l 0)) (by norm_num)) (h (l 1))
        (Finset.sum_nonneg fun i _ => sq_nonneg (ψ i (l 1))) (by positivity)
    _ = _ := by ring

omit [NeZero R] in
theorem pairCutoff_sum_diff (ψ : I → Site R R → ℝ) (P : Finset (I × I))
    (M D : ℝ) (_hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ x, ∑ i, ψ i x ^ 2 ≤ M)
    (x y : Site R R) (l : Fin 1 → Site R R)
    (hd : ∑ i, (ψ i x - ψ i y) ^ 2 ≤ D) :
    ∑ z ∈ P, cutoffDiff (pairCutoff ψ z) x y l ^ 2 ≤ 4 * M * D := by
  have he (z : I × I) : cutoffDiff (pairCutoff ψ z) x y l =
      (ψ z.1 x - ψ z.1 y) * ψ z.2 (l 0) + (ψ z.2 x - ψ z.2 y) * ψ z.1 (l 0) := by
    simp only [cutoffDiff, pairCutoff, Fin.cons_zero, Fin.cons_one]
    ring
  simp_rw [he]
  refine (sum_pair_sq (P := P) (fun i => ψ i x - ψ i y) (fun i => ψ i (l 0))).trans ?_
  calc
    _ ≤ 4 * D * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) (h (l 0))
        (Finset.sum_nonneg fun i _ => sq_nonneg (ψ i (l 0))) (by positivity)
    _ = _ := by ring

/-- The squared budget for the site cutoffs of a disjoint cell family. -/
theorem cellCutoff_sum_sq (hu : 0 < u) (hR : u ≤ R) (o : I → Site R R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (square (o i) u) (square (o j) u)) (x : Site R R) :
    ∑ i, cellCutoff u (square (o i) u) (square_nonempty (o i) hu) x ^ 2 ≤ 25 := by
  classical
  let ψ (i : I) := cellCutoff u (square (o i) u) (square_nonempty (o i) hu) x
  let S := Finset.univ.filter fun i => ψ i ≠ 0
  have hcard : S.card ≤ 25 := cutoff_overlap hu hR o hdisj x
  have hsub : ∑ i, ψ i ^ 2 = ∑ i ∈ S, ψ i ^ 2 := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      have hz : ψ i = 0 := by simpa [S] using hi
      simp [hz]
  change ∑ i, ψ i ^ 2 ≤ 25
  rw [hsub]
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      have h := cellCutoff_range hu (square (o i) u) (square_nonempty (o i) hu) x
      exact (pow_le_pow_left₀ h.1 h.2 2).trans_eq (by norm_num)
    _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard

/-- The squared changes on one bond use at most the two sets of meeting cells. -/
theorem cellCutoff_sum_diff (hu : 0 < u) (hR : u ≤ R) (o : I → Site R R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (square (o i) u) (square (o j) u))
    (x y : Site R R) (hxy : siteDist x y = 1) :
    ∑ i, (cellCutoff u (square (o i) u) (square_nonempty (o i) hu) x -
      cellCutoff u (square (o i) u) (square_nonempty (o i) hu) y) ^ 2 ≤
      50 / (u : ℝ) ^ 2 := by
  classical
  let ψ (i : I) z := cellCutoff u (square (o i) u) (square_nonempty (o i) hu) z
  let Sx := Finset.univ.filter fun i => ψ i x ≠ 0
  let Sy := Finset.univ.filter fun i => ψ i y ≠ 0
  let S := Sx ∪ Sy
  have hcard : S.card ≤ 50 := (Finset.card_union_le Sx Sy).trans
    (by have hx := cutoff_overlap hu hR o hdisj x
        have hy := cutoff_overlap hu hR o hdisj y
        change Sx.card ≤ 25 at hx
        change Sy.card ≤ 25 at hy
        omega)
  have hsub : ∑ i, (ψ i x - ψ i y) ^ 2 = ∑ i ∈ S, (ψ i x - ψ i y) ^ 2 := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      have hz : ψ i x = 0 ∧ ψ i y = 0 := by simpa [S, Sx, Sy] using hi
      simp [hz]
  change ∑ i, (ψ i x - ψ i y) ^ 2 ≤ _
  rw [hsub]
  calc
    _ ≤ ∑ _i ∈ S, (1 / (u : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      refine (cellCutoff_lipschitz hu _ _ x y).trans ?_
      gcongr
      exact_mod_cast ((ScreenRouting.maxDist_le_dist x y).trans_eq hxy)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

end SigmaModel.CostExteriorTwo


