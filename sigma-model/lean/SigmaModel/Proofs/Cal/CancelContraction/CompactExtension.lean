module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact extension of a test germ, for P2:L4944
-/

public section

namespace SigmaModel.CalCancelContraction

open Filter Metric Set
open scoped Topology

/-- A function of class `C¹` on an open neighbourhood of a compact set can be replaced
on a smaller neighbourhood by a globally `C¹` function of compact support. -/
theorem exists_compact_cOne_extension {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : X → E} (hf : ContDiffOn ℝ 1 f U) :
    ∃ g : X → E, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨r, hr, hcomp⟩ := hK.exists_isCompact_cthickening
  let b := min (δ / 2) r
  have hb : 0 < b := lt_min (half_pos hδ) hr
  have hU' : cthickening b K ⊆ U :=
    (cthickening_subset_thickening' hδ (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)) K)
      |>.trans hδU
  have hcomp' : IsCompact (cthickening b K) :=
    hcomp.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) K)
  obtain ⟨χ, hχ, _, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) (s := thickening b K)
      isOpen_thickening (t := cthickening (b / 2) K) isClosed_cthickening
      (cthickening_subset_thickening' hb (half_lt_self hb) K)
  let g := fun x => χ x • f x
  have hzero (x : X) (hx : x ∉ cthickening b K) : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hx] with y hy
    have hy' : y ∉ Function.support χ := by
      rw [hχsupp]
      exact fun h => hy (thickening_subset_cthickening _ _ h)
    simp [g, Function.notMem_support.mp hy']
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ cthickening b K
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hU' hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x hx)
  · exact HasCompactSupport.of_support_subset_isCompact hcomp' fun x hx => by
      by_contra h
      exact hx ((hzero x h).eq_of_nhds)
  · have hmem := self_subset_thickening (half_pos hb) K hx
    filter_upwards [isOpen_thickening.mem_nhds hmem] with y hy
    have he := (hχone y).1 (thickening_subset_cthickening _ _ hy)
    simp [g, he]

/-- Pointwise first-order smoothness on a compact set is enough for the extension. -/
theorem exists_compact_cOne_extension_of_at {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set X} (hK : IsCompact K) {f : X → E} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ g : X → E, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  classical
  have aux (x : K) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ ContDiffOn ℝ 1 f U := by
    obtain ⟨W, hW, hF⟩ := (hf x x.property).contDiffOn le_rfl (by simp)
    obtain ⟨U, hUW, hU, hx⟩ := _root_.mem_nhds_iff.mp hW
    exact ⟨U, hU, hx, hF.mono hUW⟩
  choose U hU hmem hF using aux
  refine exists_compact_cOne_extension hK (isOpen_iUnion hU) ?_ ?_
  · exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    exact ((hF q).contDiffAt ((hU q).mem_nhds hq)).contDiffWithinAt

end SigmaModel.CalCancelContraction
