module

public import SigmaModel.Defs.Step.DiskSplit
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Calculus of absolute majorants on a complex disk, used at L7030–L7033. -/

public section

namespace SigmaModel.DiskMajorized

variable {ι κ : Type} {U : Set ℂ} {f g : ι → ℂ → ℂ}

/-- Summable constant families have a disk majorant. -/
theorem const {c : ι → ℂ} (hc : Summable fun i => ‖c i‖) :
    DiskMajorized U (fun i _ => c i) :=
  ⟨fun i => ‖c i‖, hc, fun _ _ _ => le_rfl⟩

theorem add_family (hf : DiskMajorized U f) (hg : DiskMajorized U g) :
    DiskMajorized U (fun i z => f i z + g i z) := by
  obtain ⟨N, hN, hn⟩ := hf
  obtain ⟨M, hM, hm⟩ := hg
  exact ⟨fun i => N i + M i, hN.add hM,
    fun i z hz => (norm_add_le _ _).trans (add_le_add (hn i z hz) (hm i z hz))⟩

/-- A uniformly bounded factor preserves absolute disk majorization. -/
theorem mul_bounded (hf : DiskMajorized U f) {C : ℝ}
    (hg : ∀ i z, z ∈ U → ‖g i z‖ ≤ C) :
    DiskMajorized U (fun i z => f i z * g i z) := by
  obtain ⟨N, hN, hn⟩ := hf
  refine ⟨fun i => N i * C, hN.mul_right C, fun i z hz => ?_⟩
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hn i z hz) (hg i z hz) (norm_nonneg _) ((norm_nonneg _).trans (hn i z hz)))

theorem sub (hf : DiskMajorized U f) (hg : DiskMajorized U g) :
    DiskMajorized U (fun i z => f i z - g i z) := by
  obtain ⟨N, hN, hn⟩ := hf
  obtain ⟨M, hM, hm⟩ := hg
  exact ⟨fun i => N i + M i, hN.add hM,
    fun i z hz => (norm_sub_le _ _).trans (add_le_add (hn i z hz) (hm i z hz))⟩

/-- Finite sums preserve disk majorization. -/
theorem finset_sum {α : Type*} (S : Finset α) (F : α → ι → ℂ → ℂ)
    (hf : ∀ a ∈ S, DiskMajorized U (F a)) :
    DiskMajorized U (fun i z => ∑ a ∈ S, F a i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, summable_zero, by simp⟩
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add_family
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Restrict the indices of a disk-majorized series to a subtype. -/
theorem restrict_indices (hf : DiskMajorized U f) (p : ι → Prop) :
    DiskMajorized U (fun (i : Subtype p) z => f i.1 z) := by
  obtain ⟨N, hN, hn⟩ := hf
  exact ⟨fun i => N i.1, hN.subtype _, fun i z hz => hn i.1 z hz⟩

/-- Grouping a double series along its first coordinate preserves its local
absolute majorant. Each fixed fiber has the same local majorization. -/
theorem tsum_prod_right {F : ι × κ → ℂ → ℂ} (hf : DiskMajorized U F)
    (hU : U.Nonempty) :
    DiskMajorized U (fun i z => ∑' j, F (i, j) z) := by
  obtain ⟨N, hN, hn⟩ := hf
  obtain ⟨z₀, hz₀⟩ := hU
  have hp : ∀ p, 0 ≤ N p := fun p => (norm_nonneg _).trans (hn p z₀ hz₀)
  refine ⟨fun i => ∑' j, N (i, j),
    ((summable_prod_of_nonneg hp).mp hN).2, fun i z hz => ?_⟩
  have hs := (hN.prod_factor i).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun j => hn (i, j) z hz)
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun j => hn (i, j) z hz) (hN.prod_factor i))

theorem prod_factor {F : ι × κ → ℂ → ℂ} (hf : DiskMajorized U F) (i : ι) :
    DiskMajorized U (fun j => F (i, j)) := by
  obtain ⟨N, hN, hn⟩ := hf
  exact ⟨fun j => N (i, j), hN.prod_factor i, fun j z hz => hn (i, j) z hz⟩

end SigmaModel.DiskMajorized
