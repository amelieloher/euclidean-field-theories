module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.Fnd.Cumul.Connected
import Phi44.Proofs.Foundations.Fnd.Cumul.Inversion
import Phi44.Proofs.Foundations.Fnd.Cumul.Map

/-! The cumulant of products is the sum over connected partitions described at paper line 3519. -/

open Finset MeasureTheory

namespace Phi44.Proofs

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

public theorem leonovShiryaev : LeonovShiryaev.Stmt := by
  classical
  intro Ω _ μ _ n l X β hl _
  let M (C : Finset (Fin n)) := ∫ x, ∏ i ∈ C, X i x ∂μ
  have hM : M ∅ = 1 := by simp [M]
  let K := subsetCumulant M
  let S := (univ : Finset (Fin l))
  let m (B : Finset (Fin l)) := M (groupFiber β B)
  have hm : m ∅ = 1 := by simpa only [m, groupFiber, notMem_empty, filter_false] using hM
  have hS : S.Nonempty := ⟨⟨0, hl⟩, mem_univ _⟩
  have hi : ∀ B ⊆ S, (∑ P : Finpartition B, ∏ C ∈ P.parts, connectedSum β K C) = m B := by
    intro B _
    rw [← sum_partition_connectedSum]
    exact sum_partition_subsetCumulant M (groupFiber β B) hM
  have hc : subsetCumulant m S = connectedSum β K S :=
    subsetCumulant_unique m (connectedSum β K) S hS hm hi
  calc
    _ = subsetCumulant m S := by
      unfold jointCumulant subsetCumulant m M S
      simp only [product_groupFiber]
    _ = connectedSum β K S := hc
    _ = _ := by
      rw [connectedSum_univ]
      simp only [K, M, subsetCumulant_eq_jointCumulant]

end Phi44.Proofs
