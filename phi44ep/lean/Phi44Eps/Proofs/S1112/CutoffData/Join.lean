module

public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Proofs.S1112.CutoffData.Transforms
import Mathlib.MeasureTheory.Integral.Prod
import Phi44Eps.Proofs.S1112.CutoffData.Cosines

/-!
# The transform of a join of two fourth cumulants

Paper `paper/phi44eps.tex`, line 4391 ("The equation for `𝒱_{3,r}` follows from (e.flow.mu3) in the same way"). For a triple `B` the join of two configurations of four points by the law `K` has the transform
`μ̂(q_B, -∑_B q) μ̂'(q_{Bᶜ}, -∑_{Bᶜ} q) e^{-|∑_B q|²}`. The twenty triples `B` in (e.flow.mu3) give every split of `{1,…,6}` into two triples twice.
-/

public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace Phi44Eps.Proofs.CutoffData

private theorem rank_orderEmb {n k : ℕ} (S : Finset (Fin n)) (hS : #S = k) (j : Fin k) : #{i ∈ S | i < S.orderEmbOfFin hS j} = j := by
  have h : ({i ∈ S | i < S.orderEmbOfFin hS j} : Finset (Fin n)) = (Iio j).map (S.orderEmbOfFin hS).toEmbedding := by
    ext i
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨l, rfl⟩ : i ∈ Set.range (S.orderEmbOfFin hS) := by rw [range_orderEmbOfFin]; exact h1
      exact ⟨l, (S.orderEmbOfFin hS).lt_iff_lt.1 h2, rfl⟩
    · rintro ⟨l, h1, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (S.orderEmbOfFin hS).lt_iff_lt.2 h1⟩
  rw [h, card_map, Fin.card_Iio]

private theorem sum_orderEmb {n k : ℕ} (S : Finset (Fin n)) (hS : #S = k) (g : Fin n → ℝ) : ∑ i ∈ S, g i = ∑ j : Fin k, g (S.orderEmbOfFin hS j) := by
  have h := sum_map univ (S.orderEmbOfFin hS).toEmbedding g
  rw [map_orderEmbOfFin_univ] at h
  exact h

/-- The points with labels in a triple `B`, seen from the added point. -/
private theorem side_eq (q : Fin 6 → Space) {B : Finset (Fin 6)} (hB : #B = 3) (z : Fin 4 → Space) :
    ∑ i ∈ B, ⟪q i, pointAt z #{j ∈ B | j < i} - pointAt z (4 - 1)⟫ = configPair (tripleFrequencies q B) z := by
  have h3 : pointAt z (4 - 1) = z (Fin.last 3) := rfl
  simp only [inner_sub_right, sum_sub_distrib, h3]
  rw [← sum_inner, configPair_apply, Fin.sum_univ_castSucc, sum_orderEmb B hB, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have h1 : tripleFrequencies q B j.castSucc = q (B.orderEmbOfFin hB j) := by
      rw [tripleFrequencies, Fin.snoc_castSucc, orderEmbOfFin_apply]
      congr 1
      exact List.getD_eq_getElem _ _ (by rw [length_sort, hB]; exact j.2)
    have h2 : pointAt z (j : ℕ) = z j.castSucc := dite_eq_left (show (j : ℕ) < 4 by omega)
    rw [rank_orderEmb, h1, h2]
  · rw [tripleFrequencies, Fin.snoc_last, inner_neg_left]

private theorem pair_joinPoints (q : Fin 6 → Space) {B : Finset (Fin 6)} (hB : #B = 3) (hB' : #Bᶜ = 3) (z z' : Fin 4 → Space) (v : Space) :
    configPair q (joinPoints B z z' v) = configPair (tripleFrequencies q B) z + configPair (tripleFrequencies q Bᶜ) z' + ⟪∑ i ∈ Bᶜ, q i, v⟫ := by
  rw [← side_eq q hB, ← side_eq q hB', configPair_apply, ← sum_add_sum_compl B, sum_inner, add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp only [joinPoints, ite_eq_left hi]
  · refine sum_congr rfl fun i hi => ?_
    simp only [joinPoints, ite_eq_right (mem_compl.1 hi), inner_add_right]
    ring

/-- The transform of the join of two even measures over a triple. -/
theorem integral_cos_join {μ : Measure (Fin 4 → Space)} [IsFiniteMeasure μ] (hμ : μ.map (fun z => -z) = μ) {q : Fin 6 → Space} (hq : ∑ i, q i = 0) {B : Finset (Fin 6)}
    (hB : #B = 3) (r : ℝ) :
    ∫ z, Real.cos (r * configPair q z) ∂measureJoin heatLaw B μ μ =
      (∫ z, Real.cos (r * configPair (tripleFrequencies q B) z) ∂μ) * (∫ z, Real.cos (r * configPair (tripleFrequencies q Bᶜ) z) ∂μ) * Real.exp (-(r ^ 2 * ‖∑ i ∈ B, q i‖ ^ 2)) := by
  have hB' : #Bᶜ = 3 := by rw [card_compl, Fintype.card_fin, hB]
  have hn : ‖∑ i ∈ Bᶜ, q i‖ = ‖∑ i ∈ B, q i‖ := by
    rw [← norm_neg]
    congr 1
    rw [← sum_add_sum_compl B] at hq
    exact (eq_neg_of_add_eq_zero_left hq).symm
  have hc : Continuous fun p : ((Fin 4 → Space) × (Fin 4 → Space)) × Space =>
      Real.cos (r * configPair (tripleFrequencies q B) p.1.1 + r * configPair (tripleFrequencies q Bᶜ) p.1.2 + r * ⟪∑ i ∈ Bᶜ, q i, p.2⟫) := by fun_prop
  have hK (b : ℝ) : ∫ y, Real.cos (b + r * ⟪∑ i ∈ Bᶜ, q i, y⟫) ∂heatLaw = Real.cos b * Real.exp (-(r ^ 2 * ‖∑ i ∈ B, q i‖ ^ 2)) := by
    rw [← hn]
    exact integral_cos_heat b r _
  have h1 (a : ℝ) := integral_cos_add hμ (r • configPair (tripleFrequencies q Bᶜ)) a
  simp only [smul_apply, smul_eq_mul] at h1
  rw [measureJoin, integral_map (measurable_joinPoints B).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [pair_joinPoints q hB hB', mul_add]
  rw [integral_prod _ (integrable_cos (by fun_prop))]
  simp only [hK]
  rw [integral_mul_const, integral_prod _ (integrable_cos (by fun_prop))]
  simp only [h1]
  rw [integral_mul_const]

private theorem triples_eq : ({B : Finset (Fin 6) | Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * 3 - 3} : Finset (Finset (Fin 6))) = tripleSplits ∪ tripleSplits.image compl := by decide +kernel

private theorem disjoint_triples : Disjoint tripleSplits (tripleSplits.image compl) := by decide +kernel

/-- The twenty triples are the ten splits, counted twice. -/
theorem sum_triples {F : Finset (Fin 6) → ℝ} (hF : ∀ B, F Bᶜ = F B) : ∑ B : Finset (Fin 6) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * 3 - 3, F B = 2 * ∑ B ∈ tripleSplits, F B := by
  rw [triples_eq, sum_union disjoint_triples, sum_image fun _ _ _ _ h => compl_injective h, two_mul]
  simp only [hF]

end Phi44Eps.Proofs.CutoffData
