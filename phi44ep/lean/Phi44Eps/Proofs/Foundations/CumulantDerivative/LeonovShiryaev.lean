module

public import Phi44Eps.Statements.Foundations.FndA.Cumulants
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Connected
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Inversion
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Map

/-!
# The formula of Leonov and Shiryaev

Proof of `LeonovShiryaev.Stmt`. The connected sums over the blocks of a partition of the groups add up to the moments of the products, and the cumulants are determined by
this property (`CumulantDerivative.subsetCumulant_unique`). For an empty set of groups both sides are `1`.
-/

open Finset MeasureTheory

namespace Phi44Eps.Proofs

open CumulantDerivative

private theorem subsetCumulant_eq_jointCumulant {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] (μ : Measure Ω) (X : I → Ω → ℝ) (P : Finset I) :
    subsetCumulant (fun C => ∫ x, ∏ i ∈ C, X i x ∂μ) P =
      jointCumulant μ (fun i : P => X i.val) := by
  let e : P ↪ I := Function.Embedding.subtype _
  have he : (univ : Finset P).map e = P := by
    change (univ : Finset P).map (Function.Embedding.subtype (· ∈ P)) = P
    rw [univ_eq_attach, attach_map_val]
  let M (C : Finset I) := ∫ x, ∏ i ∈ C, X i x ∂μ
  calc
    _ = subsetCumulant M ((univ : Finset P).map e) := by rw [he]
    _ = _ := by
      rw [subsetCumulant, partitionSum_map e M, jointCumulant]
      simp only [M, prod_map]
      rfl

private theorem product_groupFiber {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] (β : I → J) (A : Finset J) (f : I → ℝ) :
    (∏ j ∈ A, ∏ i ∈ univ.filter (fun i => β i = j), f i) =
      ∏ i ∈ groupFiber β A, f i := by
  classical
  have he : A.biUnion (fun j => univ.filter (fun i => β i = j)) = groupFiber β A := by
    ext i
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, groupFiber]
    exact ⟨fun ⟨j, hj, he⟩ => he.symm ▸ hj, fun hi => ⟨β i, hi, rfl⟩⟩
  rw [← he, prod_biUnion]
  intro j _ k _ hjk
  rw [Function.onFun, disjoint_left]
  simp only [mem_filter, mem_univ, true_and]
  intro i hi hk
  exact hjk (hi.symm.trans hk)

private theorem sum_finpartition_empty {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s = ∅) (f : Finset (Finset ι) → ℝ) :
    ∑ P : Finpartition s, f P.parts = f ∅ := by
  subst hs
  change (∑ P : Finpartition (⊥ : Finset ι), f P.parts) = f ∅
  rw [Fintype.sum_unique]
  rfl

/-- The formula of Leonov and Shiryaev for the cumulants of products. -/
public theorem leonovShiryaev : LeonovShiryaev.Stmt := by
  classical
  intro Ω _ μ _ ι κ _ _ _ _ β X _
  let M (C : Finset ι) := ∫ x, ∏ i ∈ C, X i x ∂μ
  have hM : M ∅ = 1 := by simp [M]
  let K := subsetCumulant M
  let S := (univ : Finset κ)
  let m (B : Finset κ) := M (groupFiber β B)
  have hm : m ∅ = 1 := by simpa only [m, groupFiber, notMem_empty, filter_false] using hM
  have hi : ∀ B ⊆ S, (∑ P : Finpartition B, ∏ C ∈ P.parts, connectedSum β K C) = m B := by
    intro B _
    rw [← sum_partition_connectedSum]
    exact sum_partition_subsetCumulant M (groupFiber β B) hM
  have hc : subsetCumulant m S = connectedSum β K S := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h0 : subsetCumulant m S = 1 := by
        rw [subsetCumulant, sum_finpartition_empty S hS
          (fun p => (-1 : ℝ) ^ (#p - 1) * (#p - 1).factorial * ∏ B ∈ p, m B)]
        simp
      have hκ : IsEmpty κ := univ_eq_empty_iff.mp hS
      have hι : IsEmpty ι := ⟨fun i => hκ.elim (β i)⟩
      rw [h0, connectedSum_univ, filter_true_of_mem (fun π _ G hG _ => (hκ.elim hG.choose)),
        sum_finpartition_empty univ univ_eq_empty (fun p => ∏ C ∈ p, K C), prod_empty]
    · exact subsetCumulant_unique m (connectedSum β K) S hS hm hi
  calc
    _ = subsetCumulant m S := by
      unfold jointCumulant subsetCumulant m M S
      simp only [product_groupFiber]
    _ = connectedSum β K S := hc
    _ = _ := by
      rw [connectedSum_univ]
      simp only [K, M, subsetCumulant_eq_jointCumulant]

end Phi44Eps.Proofs
