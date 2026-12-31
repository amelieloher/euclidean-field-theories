module

public import Phi44Eps.Defs.Core.Cumulant
import Mathlib.Tactic.Ring

/-!
# The cumulant of three variables

The formula with moments, `E[F₀F₁F₂] - E[F₀F₁]E[F₂] - E[F₀F₂]E[F₁] - E[F₁F₂]E[F₀] + 2E[F₀]E[F₁]E[F₂]`, and its polarisation (paper `paper/phi44eps.tex`, line 955):
`2 cum(A,B,K) = cum(A+B,A+B,K) - cum(A,A,K) - cum(B,B,K)`.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.ThirdCumulant

private abbrev Partition3 := Finpartition (univ : Finset (Fin 3))

private def p01 : Partition3 := ⟨{{0, 1}, {2}}, by decide, by decide, by decide⟩
private def p02 : Partition3 := ⟨{{0, 2}, {1}}, by decide, by decide, by decide⟩
private def p12 : Partition3 := ⟨{{1, 2}, {0}}, by decide, by decide, by decide⟩

private theorem partition_eq_of_subset {P Q : Partition3} (h : Q.parts ⊆ P.parts) : P = Q := by
  ext B
  refine ⟨fun hB => ?_, fun hB => h hB⟩
  obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
  obtain ⟨C, hC, hiC⟩ := Q.exists_mem (mem_univ i)
  rwa [P.eq_of_mem_parts hB (h hC) hi hiC]

private theorem singleton_mem_parts (P : Partition3) (B : Finset (Fin 3)) (i : Fin 3)
    (hB : B ∈ P.parts) (hi : i ∉ B) (hall : ∀ j : Fin 3, j ≠ i → j ∈ B) :
    {i} ∈ P.parts := by
  obtain ⟨C, hC, hiC⟩ := P.exists_mem (mem_univ i)
  have he : C = {i} := by
    ext j
    rw [mem_singleton]
    refine ⟨fun hj => ?_, fun h => h ▸ hiC⟩
    by_contra hn
    exact hi ((P.eq_of_mem_parts hC hB hj (hall j hn)) ▸ hiC)
  exact he ▸ hC

private theorem blocks_three : ∀ B : Finset (Fin 3),
    B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {2} ∨ B = {0, 1} ∨
      B = {0, 2} ∨ B = {1, 2} ∨ B = univ := by decide

private theorem partitions3 :
    (univ : Finset Partition3) = {⊤, p01, p02, p12, ⊥} := by
  classical
  ext P
  simp only [mem_univ, true_iff, mem_insert, mem_singleton]
  by_cases ht : (univ : Finset (Fin 3)) ∈ P.parts
  · left
    apply partition_eq_of_subset
    have ht' : (⊤ : Partition3).parts = {univ} := by decide
    rwa [ht', singleton_subset_iff]
  by_cases h01 : ({0, 1} : Finset (Fin 3)) ∈ P.parts
  · right; left
    apply partition_eq_of_subset
    have hs := singleton_mem_parts P {0, 1} 2 h01 (by decide) (by decide)
    simpa only [p01, insert_subset_iff, singleton_subset_iff] using And.intro h01 hs
  by_cases h02 : ({0, 2} : Finset (Fin 3)) ∈ P.parts
  · right; right; left
    apply partition_eq_of_subset
    have hs := singleton_mem_parts P {0, 2} 1 h02 (by decide) (by decide)
    simpa only [p02, insert_subset_iff, singleton_subset_iff] using And.intro h02 hs
  by_cases h12 : ({1, 2} : Finset (Fin 3)) ∈ P.parts
  · right; right; right; left
    apply partition_eq_of_subset
    have hs := singleton_mem_parts P {1, 2} 0 h12 (by decide) (by decide)
    simpa only [p12, insert_subset_iff, singleton_subset_iff] using And.intro h12 hs
  right; right; right; right
  symm
  apply partition_eq_of_subset
  intro B hB
  rcases blocks_three B with h | h | h | h | h | h | h | h
  · exact (P.ne_empty hB h).elim
  · exact Finpartition.mem_bot_iff.mpr ⟨0, mem_univ _, h.symm⟩
  · exact Finpartition.mem_bot_iff.mpr ⟨1, mem_univ _, h.symm⟩
  · exact Finpartition.mem_bot_iff.mpr ⟨2, mem_univ _, h.symm⟩
  · exact (h01 (h ▸ hB)).elim
  · exact (h02 (h ▸ hB)).elim
  · exact (h12 (h ▸ hB)).elim
  · exact (ht (h ▸ hB)).elim

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The cumulant of three variables in terms of their moments. -/
theorem jointCumulant_fin_three (μ : Measure Ω) (F : Fin 3 → Ω → ℝ) :
    jointCumulant μ F =
      (∫ x, F 0 x * F 1 x * F 2 x ∂μ) -
      (∫ x, F 0 x * F 1 x ∂μ) * (∫ x, F 2 x ∂μ) -
      (∫ x, F 0 x * F 2 x ∂μ) * (∫ x, F 1 x ∂μ) -
      (∫ x, F 1 x * F 2 x ∂μ) * (∫ x, F 0 x ∂μ) +
      2 * (∫ x, F 0 x ∂μ) * (∫ x, F 1 x ∂μ) * (∫ x, F 2 x ∂μ) := by
  have ht : (⊤ : Partition3).parts = {{0, 1, 2}} := by decide
  have hb : (⊥ : Partition3).parts = {{0}, {1}, {2}} := by decide
  have hn : (⊤ : Partition3) ∉ ({p01, p02, p12, ⊥} : Finset Partition3) := by decide
  have h01 : p01 ∉ ({p02, p12, ⊥} : Finset Partition3) := by decide
  have h02 : p02 ∉ ({p12, ⊥} : Finset Partition3) := by decide
  have h12 : p12 ∉ ({⊥} : Finset Partition3) := by decide
  rw [jointCumulant, partitions3, sum_insert hn, sum_insert h01, sum_insert h02, sum_insert h12,
    sum_singleton, ht, hb]
  have d01 : ({0, 1} : Finset (Fin 3)) ≠ {2} := by decide
  have d02 : ({0, 2} : Finset (Fin 3)) ≠ {1} := by decide
  have d12 : ({1, 2} : Finset (Fin 3)) ≠ {0} := by decide
  norm_num [p01, p02, p12, card_insert_of_notMem, prod_insert, prod_pair, card_pair, d01, d02, d12]
  ring_nf

/-- A cumulant with a repeated entry is the covariance of the square of the centred entry with the third one. -/
theorem jointCumulant_square (μ : Measure Ω) [IsProbabilityMeasure μ] {A K : Ω → ℝ} (hA : Integrable A μ) (hK : Integrable K μ)
    (hAA : Integrable (fun ω => A ω * A ω) μ) (hAK : Integrable (fun ω => A ω * K ω) μ) (hAAK : Integrable (fun ω => A ω * A ω * K ω) μ) :
    jointCumulant μ ![A, A, K] =
      ∫ ω, (A ω - ∫ ω', A ω' ∂μ) ^ 2 * K ω ∂μ - (∫ ω, (A ω - ∫ ω', A ω' ∂μ) ^ 2 ∂μ) * ∫ ω, K ω ∂μ := by
  rw [jointCumulant_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set m := ∫ ω, A ω ∂μ with hm
  have e1 (ω : Ω) : (A ω - m) ^ 2 * K ω = A ω * A ω * K ω - 2 * m * (A ω * K ω) + m ^ 2 * K ω := by ring
  have e2 (ω : Ω) : (A ω - m) ^ 2 = A ω * A ω - 2 * m * A ω + m ^ 2 := by ring
  have j1 : Integrable (fun ω => A ω * A ω * K ω - 2 * m * (A ω * K ω)) μ := hAAK.sub (hAK.const_mul _)
  have j2 : Integrable (fun ω => A ω * A ω - 2 * m * A ω) μ := hAA.sub (hA.const_mul _)
  have i1 : ∫ ω, (A ω - m) ^ 2 * K ω ∂μ = ∫ ω, A ω * A ω * K ω ∂μ - 2 * m * ∫ ω, A ω * K ω ∂μ + m ^ 2 * ∫ ω, K ω ∂μ := by
    rw [integral_congr_ae (ae_of_all _ e1), integral_add j1 (hK.const_mul _), integral_sub hAAK (hAK.const_mul _),
      integral_const_mul, integral_const_mul]
  have i2 : ∫ ω, (A ω - m) ^ 2 ∂μ = ∫ ω, A ω * A ω ∂μ - 2 * m * m + m ^ 2 := by
    rw [integral_congr_ae (ae_of_all _ e2), integral_add j2 (integrable_const _), integral_sub hAA (hA.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [i1, i2]
  ring

/-- Polarisation of the cumulant of three variables in the first two entries. -/
theorem two_mul_jointCumulant (μ : Measure Ω) {A B K : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ)
    (hAA : Integrable (fun ω => A ω * A ω) μ) (hAB : Integrable (fun ω => A ω * B ω) μ) (hBB : Integrable (fun ω => B ω * B ω) μ)
    (hAK : Integrable (fun ω => A ω * K ω) μ) (hBK : Integrable (fun ω => B ω * K ω) μ) (hAAK : Integrable (fun ω => A ω * A ω * K ω) μ)
    (hABK : Integrable (fun ω => A ω * B ω * K ω) μ) (hBBK : Integrable (fun ω => B ω * B ω * K ω) μ) :
    2 * jointCumulant μ ![A, B, K] =
      jointCumulant μ ![fun ω => A ω + B ω, fun ω => A ω + B ω, K] - jointCumulant μ ![A, A, K] - jointCumulant μ ![B, B, K] := by
  simp only [jointCumulant_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e1 (ω : Ω) : (A ω + B ω) * (A ω + B ω) * K ω = A ω * A ω * K ω + 2 * (A ω * B ω * K ω) + B ω * B ω * K ω := by ring
  have e2 (ω : Ω) : (A ω + B ω) * (A ω + B ω) = A ω * A ω + 2 * (A ω * B ω) + B ω * B ω := by ring
  have e3 (ω : Ω) : (A ω + B ω) * K ω = A ω * K ω + B ω * K ω := by ring
  have j1 : Integrable (fun ω => A ω * A ω * K ω + 2 * (A ω * B ω * K ω)) μ := hAAK.add (hABK.const_mul _)
  have j2 : Integrable (fun ω => A ω * A ω + 2 * (A ω * B ω)) μ := hAA.add (hAB.const_mul _)
  have i1 : ∫ ω, (A ω + B ω) * (A ω + B ω) * K ω ∂μ = ∫ ω, A ω * A ω * K ω ∂μ + 2 * ∫ ω, A ω * B ω * K ω ∂μ + ∫ ω, B ω * B ω * K ω ∂μ := by
    rw [integral_congr_ae (ae_of_all _ e1), integral_add j1 hBBK, integral_add hAAK (hABK.const_mul _),
      integral_const_mul]
  have i2 : ∫ ω, (A ω + B ω) * (A ω + B ω) ∂μ = ∫ ω, A ω * A ω ∂μ + 2 * ∫ ω, A ω * B ω ∂μ + ∫ ω, B ω * B ω ∂μ := by
    rw [integral_congr_ae (ae_of_all _ e2), integral_add j2 hBB, integral_add hAA (hAB.const_mul _), integral_const_mul]
  have i3 : ∫ ω, (A ω + B ω) * K ω ∂μ = ∫ ω, A ω * K ω ∂μ + ∫ ω, B ω * K ω ∂μ := by
    rw [integral_congr_ae (ae_of_all _ e3), integral_add hAK hBK]
  rw [i1, i2, i3, integral_add hA hB]
  ring

end Phi44Eps.Proofs.ThirdCumulant
