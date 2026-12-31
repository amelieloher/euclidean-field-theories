module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Defs.S7b.LocalFactor
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Finite expansion of cumulants of linear combinations

The expansion and the disappearance of constant factors are used at lines
1359 and 1363 of the paper. All factors have the moments used in the expansion.
-/

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs

variable {Ω : Type} [MeasurableSpace Ω]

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

private theorem moments_of_allLp {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : ι → Ω → ℝ} (hF : ∀ i, ∀ p : ℝ≥0, MemLp (F i) p μ) :
    HasJointMoments μ F := by
  have hp (s : Finset ι) (p : ℝ≥0) : MemLp (fun x => ∏ j ∈ s, F j x) p μ := by
    induction s using Finset.induction_on generalizing p with
    | empty => simpa only [prod_empty] using (memLp_const (μ := μ) (p := (p : ℝ≥0∞)) (1 : ℝ))
    | insert j s hj ih =>
      simpa only [prod_insert hj] using
        (hF j (p + p)).fun_mul (ih (p + p)) (hpqr := holderTriple_double p)
  intro Q
  rw [← memLp_one_iff_integrable]
  exact_mod_cast hp Q 1

private def allLp (μ : Measure Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | ∀ p : ℝ≥0, MemLp f p μ}
  zero_mem' := fun _ => MemLp.zero
  add_mem' hf hg p := (hf p).add (hg p)
  smul_mem' a _ hf p := (hf p).const_smul a

private theorem coe_update (μ : Measure Ω) {l : ℕ} [DecidableEq (Fin l)]
    (F : Fin l → allLp μ) (i : Fin l) (x : allLp μ) :
    (fun j => (Function.update F i x j : Ω → ℝ)) =
      Function.update (fun j => (F j : Ω → ℝ)) i (x : Ω → ℝ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

private noncomputable def cumulantMultilinear (h : JointCumulant.multilinear.Stmt)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : ℕ) :
    MultilinearMap ℝ (fun _ : Fin l => allLp μ) ℝ where
  toFun F := jointCumulant μ fun i => F i
  map_update_add' := by
    intro dec F i x y
    have hdec : dec = instDecidableEqFin l := Subsingleton.elim _ _
    subst dec
    rw [coe_update, coe_update, coe_update, Submodule.coe_add]
    change jointCumulant μ (Function.update (fun j => (F j : Ω → ℝ)) i
      (fun ω => (x : Ω → ℝ) ω + (y : Ω → ℝ) ω)) = _
    simpa only [one_mul] using h Ω μ l (fun j => F j) i x y 1 (fun j => (F j).2) x.2 y.2
  map_update_smul' := by
    intro dec F i a x
    have hdec : dec = instDecidableEqFin l := Subsingleton.elim _ _
    subst dec
    have hh := h Ω μ l (fun j => F j) i x 0 a (fun j => (F j).2) x.2 (fun _ => MemLp.zero)
    have hz : jointCumulant μ (Function.update (fun j => (F j : Ω → ℝ)) i 0) = 0 := by
      have hh := h Ω μ l (fun j => F j) i 0 0 1 (fun j => (F j).2)
        (fun _ => MemLp.zero) (fun _ => MemLp.zero)
      simp only [Pi.zero_apply, mul_zero, add_zero, one_mul] at hh
      have hzero : (fun _ : Ω => (0 : ℝ)) = 0 := rfl
      rw [hzero] at hh
      exact (add_left_cancel ((add_zero _).trans hh)).symm
    simp only [coe_update, Submodule.coe_smul]
    simp only [Pi.zero_apply, add_zero] at hh
    rw [hz, add_zero] at hh
    exact hh

private theorem cumulant_constant_zero (h : PartitionCumulant.eq_zero_of_split.Stmt)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : ℕ} (hl : 1 < l) (F : Fin l → Ω → ℝ)
    (hF : ∀ j p, MemLp (F j) (p : ℝ≥0) μ) (i : Fin l) (c : ℝ) (hi : ∀ ω, F i ω = c) :
    jointCumulant μ F = 0 := by
  classical
  have hne : ({i} : Finset (Fin l)) ≠ univ := by
    intro he
    have hc := congrArg Finset.card he
    simp only [card_singleton, card_univ, Fintype.card_fin] at hc
    omega
  have : Nonempty (Fin l) := ⟨i⟩
  rw [jointCumulant_eq_partitionCumulant μ F inferInstance (moments_of_allLp hF)]
  refine h _ _ {i} (singleton_nonempty i) hne ?_ ?_
  · simp only [prod_empty, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · intro Q
    by_cases hQ : i ∈ Q
    · have hInt : Q ∩ {i} = {i} := inter_eq_right.mpr (singleton_subset_iff.mpr hQ)
      rw [hInt]
      have hp (ω : Ω) : (∏ j ∈ Q, F j ω) = c * ∏ j ∈ Q \ {i}, F j ω := by
        conv_lhs => rw [← insert_erase hQ, prod_insert (notMem_erase i Q)]
        rw [hi, sdiff_singleton_eq_erase]
      simp only [hp, prod_singleton, hi, integral_const_mul, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    · have hInt : Q ∩ {i} = ∅ := by
        apply disjoint_iff_inter_eq_empty.mp
        simpa only [disjoint_singleton_right] using hQ
      rw [hInt, sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr hInt)]
      simp only [prod_empty, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Expand every factor into a finite family of local terms, dropping scalar constants. -/
public theorem cumulant_expand (h₂ : JointCumulant.multilinear.Stmt)
    (h₃ : PartitionCumulant.eq_zero_of_split.Stmt) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : ℕ} {I : Fin l → Type} [∀ j, Fintype (I j)]
    (f : (j : Fin l) → I j → Ω → ℝ) (a : (j : Fin l) → I j → ℝ) (c : Fin l → ℝ)
    (hf : ∀ j i p, MemLp (f j i) (p : ℝ≥0) μ)
    (hc : 1 < l ∨ ∀ j, c j = 0)
    (F : Fin l → Ω → ℝ) (hF : ∀ j ω, F j ω = (∑ i, a j i * f j i ω) + c j) :
    HasJointMoments μ F ∧
      jointCumulant μ F = ∑ x : (j : Fin l) → I j,
        (∏ j, a j (x j)) * jointCumulant μ (fun j => f j (x j)) := by
  classical
  let L := cumulantMultilinear h₂ μ l
  let g (j : Fin l) (i : I j) : allLp μ := ⟨f j i, hf j i⟩
  let S (j : Fin l) : allLp μ := ∑ i, a j i • g j i
  let K (j : Fin l) : allLp μ := ⟨fun _ => c j, fun _ => memLp_const _⟩
  have hG (j : Fin l) (ω : Ω) : ((S + K) j : Ω → ℝ) ω = F j ω := by
    rw [hF]
    simp only [S, K, Pi.add_apply, Submodule.coe_add, Pi.add_apply, Submodule.coe_sum,
      Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, g]
  have hm : ∀ j p, MemLp (F j) (p : ℝ≥0) μ := by
    intro j p
    have h := ((S + K) j).2 p
    exact (funext (hG j) : ((S + K) j : Ω → ℝ) = F j) ▸ h
  refine ⟨moments_of_allLp hm, ?_⟩
  have hremove : L (S + K) = L S := by
    rcases hc with hl | hc
    · rw [L.map_add_univ, sum_eq_single univ]
      · congr 1
        funext j
        simp only [piecewise, mem_univ, ite_true]
      · intro P _ hP
        have hne : ∃ j, j ∉ P := by
          by_contra! h
          exact hP (eq_univ_of_forall h)
        obtain ⟨i, hi⟩ := hne
        exact cumulant_constant_zero h₃ hl _ (fun j => (P.piecewise S K j).2) i (c i)
          (fun ω => by simp only [piecewise, ite_eq_right hi, K])
      · simp only [mem_univ, not_true_eq_false, IsEmpty.forall_iff]
    · have hk : K = 0 := by
        funext j
        apply Subtype.ext
        funext ω
        exact hc j
      rw [hk, add_zero]
  calc
    jointCumulant μ F = L (S + K) := by
      change jointCumulant μ F = jointCumulant μ (fun j => (S + K) j)
      congr 1
      funext j ω
      exact (hG j ω).symm
    _ = L S := hremove
    _ = ∑ x : (j : Fin l) → I j, L (fun j => a j (x j) • g j (x j)) :=
      L.map_sum (fun j i => a j i • g j i)
    _ = _ := sum_congr rfl fun x _ => L.map_smul_univ (fun j => a j (x j)) (fun j => g j (x j))

end Phi44.Proofs
