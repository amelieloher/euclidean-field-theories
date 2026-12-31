module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A global smooth function which agrees with a local one near a compact set

A general fact used for `GradHistoryBlock` (P2:L3529–3551): the test is smooth only near the
input support, while the history score identity wants a test which is smooth everywhere.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.GradHistoryBlock

/-- A function which is smooth on an open set agrees, near every point of a compact subset, with
a function which is smooth on the whole space. -/
theorem exists_contDiff_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {W S : Set E} (hW : IsOpen W) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (hS : IsCompact S)
    (hSW : S ⊆ W) :
    ∃ g : E → F, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x ∈ S, g =ᶠ[𝓝 x] f := by
  obtain ⟨M, hM, hSM, hMW⟩ := exists_compact_between hS hW hSW
  obtain ⟨N, hN, hSN, hNM⟩ := exists_compact_between hS isOpen_interior hSM
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior hN.isClosed hNM
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ M
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds (hMW hx)))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hM.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have h0 : χ y = 0 := by
        by_contra hne
        have : y ∈ interior M := hsupp ▸ Function.mem_support.mpr hne
        exact hy (interior_subset this)
      rw [h0, zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hSN hx)] with y hy
    rw [(hone y).mp (interior_subset hy), one_smul]

end SigmaModel.GradHistoryBlock
