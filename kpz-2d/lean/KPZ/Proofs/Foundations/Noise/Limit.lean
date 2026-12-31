module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Measurable limits of noise expansions

A single pointwise limit, with value zero on the divergence set, is used for all
parameter families and for orthogonal systems in closed subspaces.
-/

public noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace KPZ.Foundations.Noise

/-- The limit of a convergent real sequence, extended by zero on divergent sequences. -/
def sequenceLimit (u : ℕ → ℝ) : ℝ :=
  open Classical in
  if h : ∃ c, Tendsto u atTop (𝓝 c) then h.choose else 0

theorem sequenceLimit_eq {u : ℕ → ℝ} {c : ℝ} (h : Tendsto u atTop (𝓝 c)) :
    sequenceLimit u = c := by
  have he : ∃ c, Tendsto u atTop (𝓝 c) := ⟨c, h⟩
  rw [sequenceLimit, dite_eq_left he]
  exact tendsto_nhds_unique he.choose_spec h

theorem measurable_sequenceLimit {X : Type*} [MeasurableSpace X] {u : ℕ → X → ℝ}
    (hu : ∀ n, Measurable (u n)) : Measurable fun x => sequenceLimit (fun n => u n x) := by
  classical
  let s := {x | ∃ c, Tendsto (fun n => u n x) atTop (𝓝 c)}
  have hs : MeasurableSet s := measurableSet_exists_tendsto hu
  refine measurable_of_tendsto_metrizable
    (f := fun n => s.indicator (u n)) (fun n => (hu n).indicator hs) ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  by_cases hx : x ∈ s
  · obtain ⟨c, hc⟩ := (show ∃ c, Tendsto (fun n => u n x) atTop (𝓝 c) from hx)
    simpa only [Set.indicator_of_mem hx, sequenceLimit_eq hc] using hc
  · have hx' : ¬ ∃ c, Tendsto (fun n => u n x) atTop (𝓝 c) := hx
    simpa only [Set.indicator_of_notMem hx, sequenceLimit, dite_eq_right hx'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Partial sums of the expansion along a sequence of vectors. -/
@[expose] def seriesPartial (e : ℕ → H) (ζ : ℕ → Ω → ℝ) (N : ℕ) (h : H) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, ⟪e k, h⟫_ℝ * ζ k ω

/-- The pointwise limit of the expansion, with value zero where the expansion diverges. -/
def seriesVersion (e : ℕ → H) (ζ : ℕ → Ω → ℝ) (h : H) (ω : Ω) : ℝ :=
  sequenceLimit (fun N => seriesPartial e ζ N h ω)

theorem seriesVersion_eq {e : ℕ → H} {ζ : ℕ → Ω → ℝ} {h : H} {ω : Ω} {c : ℝ}
    (hc : Tendsto (fun N => seriesPartial e ζ N h ω) atTop (𝓝 c)) :
    seriesVersion e ζ h ω = c :=
  sequenceLimit_eq hc

variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]

theorem measurable_seriesPartial (e : ℕ → H) {ζ : ℕ → Ω → ℝ}
    (hζ : ∀ k, Measurable (ζ k)) (N : ℕ) :
    Measurable (Function.uncurry (seriesPartial e ζ N)) := by
  unfold Function.uncurry seriesPartial
  exact Finset.measurable_sum _ fun k _ =>
    ((innerSL ℝ (e k)).continuous.measurable.comp measurable_fst).mul
      ((hζ k).comp measurable_snd)

theorem measurable_seriesVersion (e : ℕ → H) {ζ : ℕ → Ω → ℝ}
    (hζ : ∀ k, Measurable (ζ k)) :
    Measurable (Function.uncurry (seriesVersion e ζ)) :=
  measurable_sequenceLimit (measurable_seriesPartial e hζ)

end KPZ.Foundations.Noise
