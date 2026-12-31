module

public import Phi44.Defs.S7b.JointCumulant
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Ring

/-!
# Four independent copies and the third cumulant

The product of three signed contrasts of four copies has expectation equal
to minus half the third cumulant. All moments are kept integrable through
the expansion and finite-product integration.
-/

open MeasureTheory Finset

namespace Phi44.Proofs.GHS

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

private theorem cumulant_three (μ : Measure Ω) (F : Fin 3 → Ω → ℝ) :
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

private def selected (i : Fin 4) (a b c : Fin 4) : Finset (Fin 3) :=
  univ.filter fun k => (if k = 0 then a else if k = 1 then b else c) = i

omit [MeasurableSpace Ω] in
private theorem prod_selected (F : Fin 3 → Ω → ℝ) (z : Fin 4 → Ω) (a b c : Fin 4) :
    (∏ i : Fin 4, ∏ k ∈ selected i a b c, F k (z i)) =
      F 0 (z a) * F 1 (z b) * F 2 (z c) := by
  have h (i : Fin 4) : (∏ k ∈ selected i a b c, F k (z i)) =
      (if a = i then F 0 (z i) else 1) * (if b = i then F 1 (z i) else 1) *
        (if c = i then F 2 (z i) else 1) := by
    simp [selected, prod_filter, Fin.prod_univ_three, mul_assoc]
  simp_rw [h, prod_mul_distrib]
  simp only [eq_comm (a := a), eq_comm (a := b), eq_comm (a := c), prod_ite_eq',
    mem_univ, ite_true]

private noncomputable def contrast (j i : Fin 4) : ℝ :=
  (![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![-1, 1, 1, -1]] :
    Fin 4 → Fin 4 → ℝ) j i / 2

private noncomputable def observable (F : Fin 3 → Ω → ℝ) (z : Fin 4 → Ω) : ℝ :=
  (∑ a : Fin 4, contrast 1 a * F 0 (z a)) *
  (∑ b : Fin 4, contrast 2 b * F 1 (z b)) *
  (∑ c : Fin 4, contrast 3 c * F 2 (z c))

omit [MeasurableSpace Ω] in
private theorem observable_expand (F : Fin 3 → Ω → ℝ) (z : Fin 4 → Ω) (v : ℝ) :
    observable F z * v = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (contrast 1 a * contrast 2 b * contrast 3 c) *
      ((F 0 (z a) * F 1 (z b) * F 2 (z c)) * v) := by
  rw [observable]
  rw [sum_mul]
  simp only [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-- The algebra of the four-copy expectation in terms of normalized moments. -/
private theorem contrast_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Fin 3 → Ω → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (contrast 1 a * contrast 2 b * contrast 3 c) *
        ∏ i : Fin 4, ∫ x, ∏ k ∈ selected i a b c, F k x ∂μ) =
      -(jointCumulant μ F) / 2 := by
  rw [cumulant_three]
  simp [contrast, selected, Fin.sum_univ_four, Fin.prod_univ_four, Fin.prod_univ_three,
    prod_filter]
  ring

variable {Ω : Type*} [MeasureSpace Ω] [SigmaFinite (volume : Measure Ω)]

/-- With four copies of the given tilted law, the signed contrast product is
integrable against the joint unnormalised density and computes the cumulant. -/
public theorem weighted_observable (W : Ω → ℝ) (F : Fin 3 → Ω → ℝ)
    (hW : Integrable fun x => Real.exp (W x))
    (hZ : 0 < ∫ x, Real.exp (W x))
    [IsProbabilityMeasure (volume.tilted W)]
    (hF : HasJointMoments (volume.tilted W) F) :
    Integrable (fun z : Fin 4 → Ω =>
      (((F 0 (z 0) + F 0 (z 1) - F 0 (z 2) - F 0 (z 3)) / 2) *
        ((F 1 (z 0) - F 1 (z 1) + F 1 (z 2) - F 1 (z 3)) / 2) *
        ((-F 2 (z 0) + F 2 (z 1) + F 2 (z 2) - F 2 (z 3)) / 2)) *
          Real.exp (∑ i, W (z i))) ∧
    (∫ z : Fin 4 → Ω,
      (((F 0 (z 0) + F 0 (z 1) - F 0 (z 2) - F 0 (z 3)) / 2) *
        ((F 1 (z 0) - F 1 (z 1) + F 1 (z 2) - F 1 (z 3)) / 2) *
        ((-F 2 (z 0) + F 2 (z 1) + F 2 (z 2) - F 2 (z 3)) / 2)) *
          Real.exp (∑ i, W (z i))) =
      (∫ x, Real.exp (W x)) ^ 4 * (-(jointCumulant (volume.tilted W) F) / 2) := by
  classical
  let Z := ∫ x, Real.exp (W x)
  let μ := volume.tilted W
  let f (Q : Finset (Fin 3)) (x : Ω) := Real.exp (W x) * ∏ k ∈ Q, F k x
  have hf (Q : Finset (Fin 3)) : Integrable (f Q) :=
    (integrable_tilted_iff hW _).1 (hF Q)
  have hz : Z ≠ 0 := ne_of_gt hZ
  have hi (Q : Finset (Fin 3)) :
      (∫ x, f Q x) = Z * ∫ x, ∏ k ∈ Q, F k x ∂μ := by
    change (∫ x, f Q x) = Z * ∫ x, ∏ k ∈ Q, F k x ∂volume.tilted W
    rw [integral_tilted]
    simp_rw [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  let term (a b c : Fin 4) (z : Fin 4 → Ω) :=
    (contrast 1 a * contrast 2 b * contrast 3 c) *
      ∏ i : Fin 4, f (selected i a b c) (z i)
  have ht (a b c : Fin 4) : Integrable (term a b c) :=
    (Integrable.fintype_prod (fun i => hf (selected i a b c))).const_mul _
  have he (z : Fin 4 → Ω) :
      observable F z * Real.exp (∑ i, W (z i)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, term a b c z := by
    rw [observable_expand]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    simp only [term, f, prod_mul_distrib, Real.exp_sum, prod_selected, mul_comm]
  have ho (z : Fin 4 → Ω) :
      observable F z =
        ((F 0 (z 0) + F 0 (z 1) - F 0 (z 2) - F 0 (z 3)) / 2) *
        ((F 1 (z 0) - F 1 (z 1) + F 1 (z 2) - F 1 (z 3)) / 2) *
        ((-F 2 (z 0) + F 2 (z 1) + F 2 (z 2) - F 2 (z 3)) / 2) := by
    simp [observable, contrast, Fin.sum_univ_four]
    ring
  simp only [← ho, he]
  constructor
  · exact integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => ht a b c
  · rw [integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => ht a b c]
    simp_rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => ht _ b c),
      integral_finsetSum _ (fun c _ => ht _ _ c), term, integral_const_mul,
      integral_fintype_prod_volume_eq_prod, hi, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    rw [← contrast_sum μ F]
    simp_rw [mul_left_comm _ (Z ^ 4), ← mul_sum]
    rfl

end Phi44.Proofs.GHS
