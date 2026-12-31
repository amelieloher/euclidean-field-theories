module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Moments
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multilinear expansion in the direction coefficients

`JointCumulantLinearCombination` at L6514–6517 and L6547. The one-slot
argument follows the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/Basic.lean`.

-/

public section

open Finset MeasureTheory
open scoped NNReal

namespace SigmaModel.Bg

noncomputable section

private def allMoments {Ω R : Type*} [MeasurableSpace Ω] [RCLike R] (μ : Measure Ω) :
    Submodule R (Ω → R) where
  carrier := {f | ∀ p : ℝ≥0, MemLp f p μ}
  zero_mem' := fun _ => MemLp.zero
  add_mem' hf hg p := (hf p).add (hg p)
  smul_mem' c _ hf p := (hf p).const_smul c

variable {Ω J R : Type*} [MeasurableSpace Ω] [RCLike R] [Fintype J] [decJ : DecidableEq J]
  (μ : Measure Ω) [IsFiniteMeasure μ]

private def updatedMoment (F : J → allMoments (R := R) μ) (i : J)
    (u : allMoments (R := R) μ) (b : Finset J) : R :=
  ∫ x, ∏ j ∈ b, (Function.update F i u j : Ω → R) x ∂μ

omit [Fintype J] [IsFiniteMeasure μ] in
private theorem updatedMoment_of_mem (F : J → allMoments (R := R) μ) (i : J)
    (u : allMoments (R := R) μ) {b : Finset J} (hi : i ∈ b) :
    updatedMoment μ F i u b = ∫ x, (u : Ω → R) x * ∏ j ∈ b.erase i, (F j : Ω → R) x ∂μ := by
  unfold updatedMoment
  congr 1
  funext x
  rw [← prod_erase_mul b _ hi, Function.update_self, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [Fintype J] [IsFiniteMeasure μ] in
private theorem updatedMoment_of_notMem (F : J → allMoments (R := R) μ) (i : J)
    (u : allMoments (R := R) μ) {b : Finset J} (hi : i ∉ b) :
    updatedMoment μ F i u b = ∫ x, ∏ j ∈ b, (F j : Ω → R) x ∂μ := by
  unfold updatedMoment
  congr 1
  funext x
  exact prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

omit [Fintype J] in
private theorem updatedMoment_integrable (F : J → allMoments (R := R) μ) (i : J)
    (u : allMoments (R := R) μ) (b : Finset J) :
    Integrable (fun x => (u : Ω → R) x * ∏ j ∈ b.erase i, (F j : Ω → R) x) μ := by
  have h := Cumulants.memLp_finsetProd
    (X := fun j => (Function.update F i u j : Ω → R))
    (fun j => (Function.update F i u j).property) (insert i (b.erase i)) 1
  convert memLp_one_iff_integrable.mp h using 1
  funext x
  rw [prod_insert (notMem_erase i b), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [IsFiniteMeasure μ] in
private theorem partitionProduct_update (F : J → allMoments (R := R) μ) (i : J)
    (u : allMoments (R := R) μ) (P : Finpartition (univ : Finset J))
    {b : Finset J} (hb : b ∈ P.parts) (hi : i ∈ b) :
    (∏ c ∈ P.parts, updatedMoment μ F i u c) =
      updatedMoment μ F i u b *
        ∏ c ∈ P.parts.erase b, (∫ x, ∏ j ∈ c, (F j : Ω → R) x ∂μ) := by
  rw [← mul_prod_erase P.parts _ hb]
  congr 1
  apply prod_congr rfl
  intro c hc
  exact updatedMoment_of_notMem μ F i u fun hic =>
    ne_of_mem_erase hc (P.eq_of_mem_parts (mem_of_mem_erase hc) hb hic hi)

private def cumulantMultilinear : MultilinearMap R (fun _ : J => allMoments (R := R) μ) R where
  toFun F := jointCumulant μ (fun j => (F j : Ω → R))
  map_update_add' := by
    intro d F i u v
    have hd : d = decJ := Subsingleton.elim _ _
    subst d
    unfold jointCumulant
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro P _
    obtain ⟨b, hb, hi⟩ := P.exists_mem (mem_univ i)
    change _ * (∏ c ∈ P.parts, updatedMoment μ F i (u + v) c) =
      _ * (∏ c ∈ P.parts, updatedMoment μ F i u c) +
        _ * (∏ c ∈ P.parts, updatedMoment μ F i v c)
    simp only [partitionProduct_update μ F i _ P hb hi]
    simp only [updatedMoment_of_mem μ F i _ hi, Submodule.coe_add, Pi.add_apply, add_mul]
    rw [integral_add (updatedMoment_integrable μ F i u b)
      (updatedMoment_integrable μ F i v b)]
    ring
  map_update_smul' := by
    intro d F i c u
    have hd : d = decJ := Subsingleton.elim _ _
    subst d
    unfold jointCumulant
    rw [smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro P _
    obtain ⟨b, hb, hi⟩ := P.exists_mem (mem_univ i)
    change _ * (∏ d ∈ P.parts, updatedMoment μ F i (c • u) d) =
      c * (_ * (∏ d ∈ P.parts, updatedMoment μ F i u d))
    simp only [partitionProduct_update μ F i _ P hb hi]
    simp only [updatedMoment_of_mem μ F i _ hi, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_assoc, integral_const_mul]
    ring

private theorem linearCombination {Ω J K R : Type*} [MeasurableSpace Ω] [Fintype J]
    [DecidableEq J] [Fintype K] [RCLike R] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : J → K → Ω → R) (a : J → K → R)
    (hX : ∀ j k, ∀ p : ℝ≥0, MemLp (X j k) p μ) :
    jointCumulant μ (fun j x => ∑ k, a j k * X j k x) =
      ∑ r : J → K, (∏ j, a j (r j)) * jointCumulant μ (fun j => X j (r j)) := by
  classical
  let Y (j : J) (k : K) : allMoments (R := R) μ := ⟨X j k, hX j k⟩
  let C : MultilinearMap R (fun _ : J => allMoments (R := R) μ) R := cumulantMultilinear μ
  have h := C.map_sum (fun j k => a j k • Y j k)
  simp_rw [C.map_smul_univ, smul_eq_mul] at h
  have hsum (j : J) :
      (↑(∑ k, a j k • Y j k) : Ω → R) = fun x => ∑ k, a j k * X j k x := by
    change (allMoments μ).subtype _ = _
    rw [map_sum]
    ext x
    simp [Y, smul_eq_mul]
  simpa only [C, cumulantMultilinear, MultilinearMap.coe_mk, hsum] using h

theorem JointCumulantLinearCombination.proof : JointCumulantLinearCombination.Stmt := by
  intro Ω J K R _ _ _ _ _ μ _ X a _ hX
  exact linearCombination μ X a hX

end

end SigmaModel.Bg


