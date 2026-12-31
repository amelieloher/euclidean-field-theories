module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! PinPatchTensor, L4526: smooth ambient extensions on compact subsets of an open chart. -/

public section

namespace SigmaModel.PinPatch

open Set Filter
open scoped Topology

/-- A smooth function on an open neighbourhood of a compact set admits a global smooth
extension agreeing near the compact set. -/
theorem smooth_extension_on_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K U : Set E) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : E → F) (hf : ContDiffOn ℝ (⊤ : ENat) f U) :
    ∃ G : E → F, ContDiff ℝ (⊤ : ENat) G ∧ ∀ x ∈ K, G =ᶠ[𝓝 x] f := by
  obtain ⟨V,hV,hKV,hVU,hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨W,hW,hKW,hWV,_⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨χ,hχ,_,hsupp,heq⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ENat)) hV isClosed_closure hWV
  let G := fun x => χ x • f x
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxc : x ∉ closure V := fun h => hx (hVU h)
      have he : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
        have hzero : χ y = 0 := by
          by_contra! hn
          exact hy (subset_closure (hsupp ▸ hn))
        simp [G,hzero]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [hW.mem_nhds (hKW hx)] with y hy
    have h := (heq y).mp (subset_closure hy)
    simp [G,h]

end SigmaModel.PinPatch
