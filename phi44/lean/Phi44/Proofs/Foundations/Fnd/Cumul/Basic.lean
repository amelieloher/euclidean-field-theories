module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.Fnd.Cumul.Map
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-! Reindexing and linearity of the partition formula at paper line 1347. -/

open Finset MeasureTheory
open scoped NNReal
open scoped ENNReal

namespace Phi44.Proofs

public theorem jointCumulantReindex : JointCumulant.reindex.Stmt := by
  intro Ω ι κ _ _ _ _ _ μ _ F e _ _
  have he : (univ : Finset κ).map e.toEmbedding = univ := by
    ext x
    exact iff_of_true (mem_map.mpr ⟨e.symm x, mem_univ _, e.apply_symm_apply x⟩) (mem_univ _)
  let M (B : Finset ι) := ∫ x, ∏ j ∈ B, F j x ∂μ
  calc
    _ = ∑ P : Finpartition (univ : Finset κ), (-1 : ℝ) ^ (#P.parts - 1) *
        (#P.parts - 1).factorial * ∏ B ∈ P.parts, M (B.map e.toEmbedding) := by
      simp only [jointCumulant, M, prod_map, Equiv.toEmbedding_apply]
    _ = _ := by
      rw [← partitionSum_map e.toEmbedding M, he]
      rfl

private theorem holderTriple_double (p : ℝ≥0) :
    ENNReal.HolderTriple (↑(p + p) : ENNReal) ↑(p + p) ↑p := by
  constructor
  push_cast
  rw [← two_mul, ← two_mul, ENNReal.mul_inv, ← mul_assoc, ENNReal.mul_inv_cancel]
  · simp
  · norm_num
  · simp
  · exact Or.inl (by norm_num)
  · exact Or.inl (by simp)

private theorem integrable_mul_prod {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : ι → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ i, ∀ p : ℝ≥0, MemLp (F i) p μ) (hG : ∀ p : ℝ≥0, MemLp G p μ)
    (Q : Finset ι) : Integrable (fun x => G x * ∏ j ∈ Q, F j x) μ := by
  classical
  have hp (s : Finset ι) (p : ℝ≥0) : MemLp (fun x => ∏ j ∈ s, F j x) p μ := by
    induction s using Finset.induction_on generalizing p with
    | empty => simpa only [prod_empty] using (memLp_const (μ := μ) (p := (p : ENNReal)) (1 : ℝ))
    | insert j s hj ih =>
      simpa only [prod_insert hj] using
        (hF j (p + p)).fun_mul (ih (p + p)) (hpqr := holderTriple_double p)
  rw [← memLp_one_iff_integrable]
  exact (hG (1 + 1)).fun_mul (hp Q (1 + 1)) (hpqr := holderTriple_double 1)

public theorem jointCumulantMultilinear : JointCumulant.multilinear.Stmt := by
  intro Ω _ μ _ l F i G G' a hF hG hG'
  let A (H : Ω → ℝ) (Q : Finset (Fin l)) : ℝ :=
    ∫ x, ∏ j ∈ Q, Function.update F i H j x ∂μ
  have hother (H : Ω → ℝ) (Q : Finset (Fin l)) (hi : i ∉ Q) :
      A H Q = ∫ x, ∏ j ∈ Q, F j x ∂μ := by
    unfold A
    congr 1
    funext x
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  have hhere (H : Ω → ℝ) (Q : Finset (Fin l)) (hi : i ∈ Q) :
      A H Q = ∫ x, H x * ∏ j ∈ Q.erase i, F j x ∂μ := by
    unfold A
    congr 1
    funext x
    rw [← insert_erase hi, prod_insert (notMem_erase i Q), Function.update_self]
    congr 1
    exact prod_congr (by simp) fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hblock (Q : Finset (Fin l)) (hi : i ∈ Q) :
      A (fun x => a * G x + G' x) Q = a * A G Q + A G' Q := by
    rw [hhere _ _ hi, hhere _ _ hi, hhere _ _ hi]
    simp_rw [add_mul, mul_assoc]
    rw [integral_add ((integrable_mul_prod hF hG _).const_mul a)
      (integrable_mul_prod hF hG' _), integral_const_mul]
  change (∑ P : Finpartition (univ : Finset (Fin l)),
    (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial * ∏ Q ∈ P.parts, A _ Q) = _
  unfold jointCumulant
  change _ = a * (∑ P : Finpartition (univ : Finset (Fin l)),
    (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial * ∏ Q ∈ P.parts, A G Q) +
    ∑ P : Finpartition (univ : Finset (Fin l)),
      (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial * ∏ Q ∈ P.parts, A G' Q
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro P _
  obtain ⟨Q, hQ, hi⟩ := P.exists_mem (mem_univ i)
  have he (H : Ω → ℝ) :
      (∏ R ∈ P.parts, A H R) =
        A H Q * ∏ R ∈ P.parts.erase Q, ∫ x, ∏ j ∈ R, F j x ∂μ := by
    rw [← mul_prod_erase _ _ hQ]
    congr 1
    apply prod_congr rfl
    intro R hR
    exact hother _ _ fun hir => (ne_of_mem_erase hR)
      (P.eq_of_mem_parts (mem_of_mem_erase hR) hQ hir hi)
  rw [he, he, he, hblock Q hi]
  ring

end Phi44.Proofs
