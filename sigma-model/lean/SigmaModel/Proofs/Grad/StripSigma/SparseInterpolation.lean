module

public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Set.Finite.Lattice

/-!
# Interpolation on sparse supports

This construction supplies the precision in the counterexample to the plane
resolvent step for `GradStripSigma` (P2:L3288).
-/

public section

namespace SigmaModel.GradStripSigma

open Classical in
/-- Prescribe the weighted sums on countably many infinite supports whose pairwise
intersections are finite. The multiplier has finite intersection with each support. -/
theorem interpolate_sparse_rows {X 𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    (F : ℕ → X → 𝕜) (b : ℕ → 𝕜)
    (hi : ∀ i, (Function.support (F i)).Infinite)
    (hf : ∀ i j, i ≠ j → (Function.support (F i) ∩ Function.support (F j)).Finite) :
    ∃ k : X → 𝕜, ∀ i, HasSum (fun z => k z * F i z) (b i) := by
  have hex (i : ℕ) : ∃ z, F i z ≠ 0 ∧ ∀ j < i, F j z = 0 := by
    let U := ⋃ j ∈ Set.Iio i, Function.support (F i) ∩ Function.support (F j)
    have hU : U.Finite := by
      exact (Set.finite_Iio i).biUnion fun j hj => hf i j (ne_of_gt hj)
    obtain ⟨z, hz, hnot⟩ := (hi i).exists_notMem_finite hU
    refine ⟨z, hz, fun j hj => ?_⟩
    by_contra h
    exact hnot (Set.mem_iUnion₂.mpr ⟨j, hj, hz, h⟩)
  choose p hp using hex
  have hinj : Function.Injective p := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((hp i).1 (h ▸ (hp j).2 i hij))
    · exact hij
    · exact False.elim ((hp j).1 (h.symm ▸ (hp i).2 j hij))
  let c (i : ℕ) : 𝕜 := Nat.strongRecOn i fun n prev =>
    (b n - ∑ j : Fin n, prev j j.isLt * F n (p j)) / F n (p n)
  have hc (i : ℕ) : c i * F i (p i) = b i - ∑ j : Fin i, c j * F i (p j) := by
    conv_lhs => unfold c; rw [Nat.strongRecOn_eq]
    exact div_mul_cancel₀ _ (hp i).1
  let k (z : X) := if h : z ∈ Set.range p then c (Classical.choose h) else 0
  have hk (j : ℕ) : k (p j) = c j := by
    dsimp only [k]
    rw [dite_eq_left (Set.mem_range_self j)]
    exact congrArg c (hinj (Classical.choose_spec (Set.mem_range_self j)))
  refine ⟨k, fun i => (hinj.hasSum_iff (fun z hz => by
    dsimp only [k]
    rw [dite_eq_right hz, zero_mul])).mp ?_⟩
  change HasSum (fun j => k (p j) * F i (p j)) (b i)
  simp only [hk]
  have hz (j : ℕ) (hj : j ∉ Finset.range (i+1)) : c j * F i (p j) = 0 := by
    rw [(hp j).2 i (by simpa using hj), mul_zero]
  have hs := hasSum_sum (s := Finset.range (i+1))
    (fun j _ => hasSum_ite_eq j (c j * F i (p j)))
  have hval : ∑ j ∈ Finset.range (i+1), c j * F i (p j) = b i := by
    rw [Finset.sum_range_succ, hc,
      Fin.sum_univ_eq_sum_range (fun j : ℕ => c j * F i (p j))]
    ring
  rw [hval] at hs
  refine hs.congr_fun fun j => ?_
  by_cases hj : j ∈ Finset.range (i+1)
  · rw [Finset.sum_eq_single j (fun _ _ h => ite_eq_right (Ne.symm h))
      (fun h => (h hj).elim), ite_eq_left rfl]
  · rw [hz j hj]
    exact (Finset.sum_eq_zero fun l hl => ite_eq_right (ne_of_mem_of_not_mem hl hj).symm).symm

end SigmaModel.GradStripSigma

