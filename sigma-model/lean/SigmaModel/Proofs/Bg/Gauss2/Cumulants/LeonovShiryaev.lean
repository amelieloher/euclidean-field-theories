module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Connected
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Moments
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments

/-!
# Cumulants of products

`LeonovShiryaev` at L6514–6517 and L6549–6554, including empty groups.
Adapted from the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/LeonovShiryaev.lean`.

-/

public section

open Finset MeasureTheory
open scoped NNReal

namespace SigmaModel.Bg

open Cumulants

private theorem product_groupFiber {I J R : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] [CommMonoid R] (group : I → J) (s : Finset J) (f : I → R) :
    (∏ j ∈ s, ∏ i ∈ univ.filter (fun i => group i = j), f i) =
      ∏ i ∈ groupFiber group s, f i := by
  have he : s.biUnion (fun j => univ.filter (fun i => group i = j)) = groupFiber group s := by
    ext i
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, groupFiber]
    exact ⟨fun ⟨j, hj, h⟩ => h.symm ▸ hj, fun hi => ⟨group i, hi, rfl⟩⟩
  rw [← he, prod_biUnion]
  intro j _ k _ hjk
  rw [Function.onFun, disjoint_left]
  simp only [mem_filter, mem_univ, true_and]
  exact fun i hi hk => hjk (hi.symm.trans hk)

open Classical in
private theorem leonovShiryaev {Ω R : Type*} [MeasurableSpace Ω] [RCLike R]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m k : ℕ)
    (X : Fin m → Ω → R) (group : Fin m → Fin k)
    (hk : 0 < k) (hX : ∀ i, ∀ p : ℝ≥0, MemLp (X i) p μ) :
    let F := fun j x => ∏ i ∈ univ.filter (fun i => group i = j), X i x
    (∀ s : Finset (Fin m), Integrable (fun x => ∏ i ∈ s, X i x) μ) ∧
    (∀ s : Finset (Fin k), Integrable (fun x => ∏ j ∈ s, F j x) μ) ∧
    jointCumulant μ F =
      ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin m)))).filter
        (ConnectsGroups group), ∏ b ∈ π.parts, jointCumulant μ (fun i : b => X i) := by
  classical
  let F := fun j x => ∏ i ∈ univ.filter (fun i => group i = j), X i x
  have hI (s : Finset (Fin m)) : Integrable (fun x => ∏ i ∈ s, X i x) μ :=
    memLp_one_iff_integrable.mp (memLp_finsetProd hX s 1)
  have hF (s : Finset (Fin k)) (x : Ω) :
      (∏ j ∈ s, F j x) = ∏ i ∈ groupFiber group s, X i x :=
    product_groupFiber group s (fun i => X i x)
  change (∀ s, Integrable (fun x => ∏ i ∈ s, X i x) μ) ∧
    (∀ s, Integrable (fun x => ∏ j ∈ s, F j x) μ) ∧ jointCumulant μ F = _
  refine ⟨hI, fun s => by simp only [hF]; exact hI (groupFiber group s), ?_⟩
  let M (b : Finset (Fin m)) := ∫ x, ∏ i ∈ b, X i x ∂μ
  have hM : M ∅ = 1 := by simp [M]
  let K := subsetCumulant M
  let N (b : Finset (Fin k)) := M (groupFiber group b)
  have hN : N ∅ = 1 := by simpa only [N, groupFiber, notMem_empty, filter_false] using hM
  have hi (s : Finset (Fin k)) :
      (∑ P : Finpartition s, ∏ b ∈ P.parts, connectedSum group K b) = N s := by
    rw [← sum_partition_connectedSum]
    exact sum_partition_subsetCumulant M (groupFiber group s) hM
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  calc
    _ = subsetCumulant N univ := by
      simp only [jointCumulant, subsetCumulant, N, M, hF]
    _ = connectedSum group K univ :=
      subsetCumulant_unique N _ univ hne hN (fun s _ => hi s)
    _ = _ := by
      rw [connectedSum_univ]
      simp only [K, M, subsetCumulant_eq_jointCumulant]

theorem LeonovShiryaev.proof : LeonovShiryaev.Stmt := by
  intro Ω R _ _ μ _ m k X group hk hX
  exact leonovShiryaev μ m k X group hk hX

end SigmaModel.Bg
