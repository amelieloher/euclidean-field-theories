module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Insert
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # The formal cumulant of a split function vanishes

Induction on the index set: `t ↦ m(B) + t (m(B ∪ {a}) - m({a}) m(B))` splits on the smaller set, so its partition sum is zero for all `t`; the derivative at `0` is the
partition sum of `m` on the larger set. -/

open Finset

namespace Phi44Eps.Proofs

open CumulantAlgebra

private theorem partitionSum_split {ι : Type*} [DecidableEq ι] (s S : Finset ι)
    (hS : S ⊆ s) (hSn : S.Nonempty) (hSc : (s \ S).Nonempty)
    (M : Finset ι → ℝ) (hM : M ∅ = 1)
    (hf : ∀ B ⊆ s, M B = M (B ∩ S) * M (B \ S)) :
    (∑ P : Finpartition s, (-1 : ℝ) ^ (#P.parts - 1) * (#P.parts - 1).factorial *
      ∏ B ∈ P.parts, M B) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing S M
  rename_i s ih
  obtain ⟨a, ha⟩ := hSn
  have has := hS ha
  let r := s.erase a
  have har : a ∉ r := notMem_erase _ _
  have hrs : r ⊆ s := erase_subset _ _
  have hsr : insert a r = s := insert_erase has
  have he (B : Finset ι) (hB : B ⊆ r) :
      M (insert a B) = M (insert a (B ∩ S)) * M (B \ S) := by
    conv_lhs => rw [hf _ (by rw [insert_subset_iff]; exact ⟨has, hB.trans hrs⟩)]
    apply congrArg₂ (· * ·)
    · apply congrArg M
      ext x
      simp only [mem_insert, mem_inter]
      constructor
      · rintro ⟨rfl | hx, hSx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hSx⟩
      · rintro (rfl | ⟨hx, hSx⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr hx, hSx⟩
    · apply congrArg M
      ext x
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro ⟨rfl | hx, hSx⟩
        · exact (hSx ha).elim
        · exact ⟨hx, hSx⟩
      · exact fun ⟨hx, hSx⟩ => ⟨Or.inr hx, hSx⟩
  have hrSn : r.Nonempty := hSc.mono fun x hx =>
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp hx).2 (h.symm ▸ ha), (mem_sdiff.mp hx).1⟩
  by_cases hsingle : S.erase a = ∅
  · have hSa : S = {a} := by rw [← insert_erase ha, hsingle]; rfl
    have hcov (B : Finset ι) (hB : B ⊆ r) : M (insert a B) - M {a} * M B = 0 := by
      have hno : a ∉ B := fun h => har (hB h)
      have hdis : Disjoint B S := by rw [hSa, disjoint_singleton_right]; exact hno
      rw [he B hB, disjoint_iff_inter_eq_empty.mp hdis, sdiff_eq_self_of_disjoint hdis]
      exact sub_self _
    conv_lhs => rw [← hsr, partitionSum_insert har hrSn]
    apply sum_eq_zero
    intro P _
    rw [show (∑ B ∈ P.parts, (M (insert a B) - M {a} * M B) *
        ∏ C ∈ P.parts.erase B, M C) = 0 from sum_eq_zero
        (fun B hB => by rw [hcov B (P.le hB), zero_mul]), mul_zero]
  · let A := S.erase a
    have hAr : A ⊆ r := erase_subset_erase a hS
    have hA : A.Nonempty := nonempty_iff_ne_empty.mpr hsingle
    have heA (B : Finset ι) (hB : B ⊆ r) : B ∩ A = B ∩ S ∧ B \ A = B \ S := by
      have hno : a ∉ B := fun h => har (hB h)
      exact ⟨by ext x; simp only [mem_inter, mem_erase, A]; grind,
        by ext x; simp only [mem_sdiff, mem_erase, A]; grind⟩
    have hAc : (r \ A).Nonempty := by
      have := (heA r Subset.rfl).2
      rw [this]
      exact hSc.mono fun x hx =>
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (mem_sdiff.mp hx).2 (h.symm ▸ ha),
          (mem_sdiff.mp hx).1⟩, (mem_sdiff.mp hx).2⟩
    let m (t : ℝ) (B : Finset ι) := M B + t * (M (insert a B) - M {a} * M B)
    have hm0 (t : ℝ) : m t ∅ = 1 := by simp [m, hM]
    have hmf (t : ℝ) (B : Finset ι) (hB : B ⊆ r) :
        m t B = m t (B ∩ A) * m t (B \ A) := by
      rw [(heA B hB).1, (heA B hB).2]
      have hi : B ∩ S ⊆ r := inter_subset_left.trans hB
      have hd : B \ S ⊆ r := sdiff_subset.trans hB
      have hdis : Disjoint (B \ S) S := disjoint_sdiff_self_left
      have hzero : M (insert a (B \ S)) - M {a} * M (B \ S) = 0 := by
        rw [he _ hd, disjoint_iff_inter_eq_empty.mp hdis, sdiff_eq_self_of_disjoint hdis]
        exact sub_self _
      unfold m
      rw [hzero, mul_zero, add_zero, he _ hB]
      conv_lhs => rw [hf B (hB.trans hrs)]
      ring
    have hp (t : ℝ) := ih r (erase_ssubset has) A hAr hA hAc (m t) (hm0 t) (hmf t)
    have hh := hasDerivWithinAt_partitionSum (t := 0) (U := Set.univ) har hrSn
      (m := m) (M := M) (by intro B _; simp [m])
      (by
        intro B _
        simpa only [m, id_eq, one_mul] using
          (((hasDerivAt_id (0 : ℝ)).mul_const (M (insert a B) - M {a} * M B)).const_add
            (M B)).hasDerivWithinAt)
    have hc := hasDerivWithinAt_univ.mp hh
    rw [show _ = (fun _ : ℝ => (0 : ℝ)) from funext hp] at hc
    have hd := hc.deriv
    rw [deriv_const] at hd
    exact hsr ▸ hd.symm

/-- The target `PartitionCumulantSplit`. -/
public theorem partitionCumulantSplit : PartitionCumulantSplit.Stmt := by
  intro ι _ _ m S hSn hS hM hf
  have hSc : ((univ : Finset ι) \ S).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    exact hS (Subset.antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp h))
  exact partitionSum_split univ S (subset_univ _) hSn hSc m hM (fun B _ => hf B)

end Phi44Eps.Proofs
