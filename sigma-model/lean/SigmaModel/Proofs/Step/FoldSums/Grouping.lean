module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute summation after grouping by a key, for RestoreFoldSums (L1885–L1893). -/

public section

namespace SigmaModel

/-- Grouping an absolutely summable family by any map preserves absolute summability. -/
theorem summable_norm_grouped {ι κ E : Type*} [NormedAddCommGroup E]
    (key : ι → κ) (f : ι → E) (hf : Summable fun i => ‖f i‖) :
    Summable fun k => ‖∑' i : {i // key i = k}, f i.1‖ := by
  have h := (hf.hasSum.tsum_fiberwise key).summable
  exact h.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_tsum_le_tsum_norm (hf.subtype _))

/-- Indicator notation for the same grouped sum. -/
theorem tsum_group_indicator {ι κ E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [DecidableEq κ] (key : ι → κ) (f : ι → E) (k : κ) :
    (∑' i, if key i = k then f i else 0) = ∑' i : {i // key i = k}, f i.1 := by
  change _ = ∑' i : ↥({i | key i = k} : Set ι), f i.1
  rw [tsum_subtype]
  apply tsum_congr
  intro i
  by_cases hi : key i = k <;> simp [Set.indicator, hi]

/-- Adding two absolutely summable families preserves absolute summability. -/
theorem summable_norm_add_family {ι E : Type*} [NormedAddCommGroup E]
    {f g : ι → E} (hf : Summable fun i => ‖f i‖) (hg : Summable fun i => ‖g i‖) :
    Summable fun i => ‖f i + g i‖ :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)

/-- Finite linear combinations of absolutely summable families are absolutely summable. -/
theorem summable_norm_finset_family {ι κ E : Type*} [NormedAddCommGroup E]
    (S : Finset κ) (f : κ → ι → E)
    (hf : ∀ k ∈ S, Summable fun i => ‖f k i‖) :
    Summable fun i => ‖∑ k ∈ S, f k i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ((hf k (Finset.mem_insert_self _ _)).add hs).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)

/-- Summing the second index of an absolutely summable double family preserves absolute
summability over the first index. -/
theorem summable_norm_tsum_right {ι κ E : Type*} [NormedAddCommGroup E]
    (f : ι × κ → E) (hf : Summable fun p => ‖f p‖) :
    Summable fun i => ‖∑' j, f (i, j)‖ := by
  have hs := (summable_prod_of_nonneg (fun p => norm_nonneg (f p))).mp hf
  exact hs.2.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => norm_tsum_le_tsum_norm (hs.1 i))

end SigmaModel
