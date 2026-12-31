module

public import YMFlow.Defs.Correlation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Infinite-volume limits exist

`exists_isInfiniteVolumeLimit`: for every `N`, every `β` and every side unit `L₂` there is an
infinite-volume limit of Wilson's laws along the multiples of `L₂` (`IsInfiniteVolumeLimit`,
`Defs/Correlation.lean`). So the conclusion of Theorem M1, which bounds every such limit, is never
empty. The fields of `ℤ⁴` form a compact metrizable space (a countable product of copies of the
compact second countable group `SU(N)`; Urysohn's metrization theorem), so the probability measures
on them form a compact metrizable space (Prokhorov; the Lévy–Prokhorov metric), and the images of
Wilson's laws on the tori of sides `L₂ (k + 1)` have a convergent subsequence.

This closes the second question that `Defs/Correlation.lean` (a file of statements) leaves open, "the
existence of limits for every `L₂`".
-/

public section

noncomputable section

namespace YMFlow

open MeasureTheory Filter Topology

/-- For every `N`, `β` and `L₂` there is an infinite-volume limit of Wilson's laws at `β` along the
multiples of `L₂`: a subsequential weak limit of the images of Wilson's laws on the tori of sides
`L₂ (k + 1)`, which exists because `ProbabilityMeasure (Field ℤ (SU N))` is compact and metrizable. -/
theorem exists_isInfiniteVolumeLimit (N : ℕ) (β : ℝ) (L₂ : ℕ+) :
    ∃ μ : ProbabilityMeasure (Field ℤ (SU N)), IsInfiniteVolumeLimit N β L₂ μ := by
  let s : ℕ → ℕ+ := fun k => L₂ * ⟨k + 1, Nat.succ_pos k⟩
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    (isCompact_univ (X := ProbabilityMeasure (Field ℤ (SU N)))).isSeqCompact
      (x := fun k => periodicWilson N β (s k)) (fun _ => Set.mem_univ _)
  refine ⟨μ, fun k => s (φ k), fun k => ?_, ?_, hlim⟩
  · simp [s, PNat.mul_coe]
  · refine tendsto_atTop_mono (fun k => ?_) hφ.tendsto_atTop
    change φ k ≤ (L₂ : ℕ) * (φ k + 1)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ L₂.pos)

end YMFlow
