module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Insert
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Grade
import Mathlib.Tactic.Ring

/-! # Inversion of the partition sums of moments and cumulants

The moments are the sums over partitions of products of cumulants, and this determines the cumulants. -/

open Finset

namespace Phi44Eps.Proofs.CumulantDerivative

variable {ι : Type*} [DecidableEq ι]

/-- The cumulant polynomial on a subset of the index set. -/
@[expose] public noncomputable def subsetCumulant (M : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ P : Finpartition s, (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
    ∏ B ∈ P.parts, M B

private theorem indiscrete_parts (s : Finset ι) (h : s.Nonempty) :
    (⊤ : Finpartition s).parts = {s} := by
  apply Subset.antisymm (Finpartition.parts_top_subset s)
  obtain ⟨B, hB⟩ := (⊤ : Finpartition s).parts_nonempty h.ne_empty
  obtain rfl := mem_singleton.mp (Finpartition.parts_top_subset s hB)
  exact singleton_subset_iff.mpr hB

private theorem subsetCumulant_singleton (M : Finset ι → ℝ) (a : ι) :
    subsetCumulant M {a} = M {a} := by
  let _ : Unique (Finpartition ({a} : Finset ι)) := (Finset.isAtom_singleton a).uniqueFinpartition (P := ⊤)
  rw [subsetCumulant, Fintype.sum_unique]
  change ((-1 : ℝ) ^ (#({{a}} : Finset (Finset ι)) - 1) *
    (#({{a}} : Finset (Finset ι)) - 1).factorial *
    ∏ B ∈ ({{a}} : Finset (Finset ι)), M B) = M {a}
  simp

/-- The moment on a finite set is the sum of products of cumulants of the blocks. -/
public theorem sum_partition_subsetCumulant (M : Finset ι → ℝ) (s : Finset ι) (hM : M ∅ = 1) :
    (∑ P : Finpartition s, ∏ B ∈ P.parts, subsetCumulant M B) = M s := by
  classical
  induction s using Finset.strongInductionOn generalizing M
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · change (∑ P : Finpartition (⊥ : Finset ι), ∏ B ∈ P.parts, subsetCumulant M B) = M ∅
    rw [hM, Fintype.sum_unique]
    rfl
  let r := s.erase a
  have hrs : r ⊂ s := erase_ssubset ha
  have ha' : a ∉ r := notMem_erase _ _
  have he : insert a r = s := insert_erase ha
  let m (t : ℝ) (B : Finset ι) := M B + t * (M (insert a B) - M {a} * M B)
  have hm (t : ℝ) : m t ∅ = 1 := by simp [m, hM]
  have hI (t : ℝ) := ih r hrs (m t) (hm t)
  have h0 : m 0 = M := funext (fun B => by simp [m])
  have hd (B : Finset ι) :
      HasDerivAt (fun t => m t B) (M (insert a B) - M {a} * M B) 0 := by
    simpa only [m, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (M (insert a B) - M {a} * M B)).const_add (M B))
  have hk (P : Finpartition r) (B : Finset ι) (hB : B ∈ P.parts) :
      HasDerivAt (fun t => subsetCumulant (m t) B) (subsetCumulant M (insert a B)) 0 :=
    hasDerivWithinAt_univ.mp <| hasDerivWithinAt_partitionSum
      (fun h => ha' (P.le hB h)) (P.nonempty_of_mem_parts hB)
      (fun C _ _ => congrFun h0 C) (fun C _ _ => (hd C).hasDerivWithinAt)
  have hsum : HasDerivAt (fun t => ∑ P : Finpartition r, ∏ B ∈ P.parts, subsetCumulant (m t) B)
      (∑ P : Finpartition r, ∑ B ∈ P.parts, subsetCumulant M (insert a B) *
        ∏ C ∈ P.parts.erase B, subsetCumulant M C) 0 := by
    apply HasDerivAt.fun_sum
    intro P _
    have h := HasDerivAt.fun_finsetProd (fun B hB => hk P B hB)
    simpa only [h0, smul_eq_mul, mul_comm] using h
  have hf := funext hI
  rw [hf] at hsum
  have hsum_eq := hsum.unique (hd r)
  calc
    _ = ∑ P : Finpartition (insert a r), ∏ B ∈ P.parts, subsetCumulant M B := by rw [he]
    _ = M s := by
      rw [partitionProducts_insert ha', subsetCumulant_singleton, hsum_eq, he]
      have h := hI 0
      rw [h0] at h
      rw [h]
      ring

/-- Uniqueness of the cumulants determined by the moment partition formula. -/
public theorem subsetCumulant_unique (M K : Finset ι → ℝ) (s : Finset ι) (hs : s.Nonempty)
    (hM : M ∅ = 1) (hK : ∀ B ⊆ s, (∑ P : Finpartition B, ∏ C ∈ P.parts, K C) = M B) :
    subsetCumulant M s = K s := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  have ht := indiscrete_parts s hs
  have hp (P : Finpartition s) (hP : P ≠ ⊤) :
      (∏ B ∈ P.parts, subsetCumulant M B) = ∏ B ∈ P.parts, K B := by
    apply prod_congr rfl
    intro B hB
    have hss : B ⊂ s := by
      refine ssubset_of_subset_of_ne (P.le hB) ?_
      rintro rfl
      apply hP
      apply Finpartition.ext
      rw [ht]
      ext C
      simp only [mem_singleton]
      exact ⟨fun hC => le_antisymm (P.le hC) (by
        have hCB : C = B := by
          obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
          exact P.eq_of_mem_parts hC hB hx (P.le hC hx)
        exact hCB.ge), fun h => h ▸ hB⟩
    exact ih B hss (P.nonempty_of_mem_parts hB) fun C hC => hK C (hC.trans (P.le hB))
  have he := (sum_partition_subsetCumulant M s hM).trans (hK s Subset.rfl).symm
  rw [← Finset.sum_erase_add _ _ (mem_univ (⊤ : Finpartition s)),
    ← Finset.sum_erase_add _ _ (mem_univ (⊤ : Finpartition s)), ht,
    prod_singleton, prod_singleton] at he
  have hsums : (∑ P ∈ (univ : Finset (Finpartition s)).erase ⊤,
      ∏ B ∈ P.parts, subsetCumulant M B) =
      ∑ P ∈ (univ : Finset (Finpartition s)).erase ⊤, ∏ B ∈ P.parts, K B :=
    sum_congr rfl fun P hP => hp P (ne_of_mem_erase hP)
  rw [hsums] at he
  exact add_left_cancel he

end Phi44Eps.Proofs.CumulantDerivative
