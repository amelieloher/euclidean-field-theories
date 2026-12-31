module

public import SigmaModel.Statements.Bg.Sphere.Bridges
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# SpinExtension

A compactly supported cutoff preserves the germ of the smooth extension used at L213–L215.

-/

public section

open ContDiff Topology
open scoped Manifold

namespace SigmaModel.Bg

private theorem isCompact_ambientConfig_range {ι : Type*} [Fintype ι] (n : ℕ) :
    IsCompact (Set.range (ambientConfig : Config ι n → ι → Amb n)) :=
  isCompact_range (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))

theorem SpinExtension.proof : SpinExtension.Stmt := by
  intro ι E _ _ _ n k U F hU hq hF
  have hc := isCompact_ambientConfig_range (ι := ι) n
  obtain ⟨K, hK, hinside, hKU⟩ := exists_compact_between hc hU (Set.range_subset_iff.2 hq)
  obtain ⟨f, hf1, hf0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ι → Amb n)
      hc.isClosed hinside
  have hfs : ContDiff ℝ ∞ (f : (ι → Amb n) → ℝ) := f.contMDiff.contDiff
  refine ⟨fun v => f v • F v, ?_, fun q => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ U
    · exact (hfs.of_le (by exact_mod_cast le_top)).contDiffAt.smul
        (hF.contDiffAt (hU.mem_nhds hv))
    · have hzero : (fun w => f w • F w) =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hv (hKU h)] with w hw
        rw [hf0 w hw, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [hf1.filter_mono (nhds_le_nhdsSet (Set.mem_range_self q))] with v hv
    rw [hv, one_smul]

end SigmaModel.Bg
