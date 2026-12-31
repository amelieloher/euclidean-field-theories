/-
Copyright 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import KPZ.Defs.RandomMeasure.VagueTopology
import Mathlib.MeasureTheory.Measure.Regular

/-! # Basic lemmas on the vague topology

Compactly supported test integrals are finite and continuous for the vague topology, and vague
convergence is the convergence of every compactly supported test pairing.

Adapted from `Critical2DKPZ/RandomMeasure/VagueTopology.lean` (S. Armstrong, Critical2DKPZ, public
Lean library).
-/

public section

open MeasureTheory Filter
open scoped CompactlySupported Topology

noncomputable section

namespace KPZ.RandomMeasure

/-- The compactly supported vague test is integrable. -/
theorem integrable_vagueTest {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
    (μ : PositiveRadonMeasure X)
    (f : C_c(X, ℝ)) : Integrable f μ.measure := by
  let _ : IsLocallyFiniteMeasure μ.measure := μ.2
  exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

/-- The vague test pairing is continuous. -/
theorem continuous_vaguePairing {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X] (f : C_c(X, ℝ)) :
    Continuous (fun μ : PositiveRadonMeasure X => vaguePairing μ f) := by
  have h : Continuous (fun μ : PositiveRadonMeasure X => fun g : C_c(X, ℝ) =>
      vaguePairing μ g) := continuous_induced_dom
  exact (continuous_apply f).comp h

/-- Vague convergence is equivalent to convergence of every compactly supported continuous test
pairing. -/
theorem tendsto_vague_iff_forall_test {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
    {ι : Type*} {l : Filter ι} (μ : ι → PositiveRadonMeasure X)
    (ν : PositiveRadonMeasure X) :
    Tendsto μ l (𝓝 ν) ↔ ∀ f : C_c(X, ℝ),
      Tendsto (fun i => vaguePairing (μ i) f) l (𝓝 (vaguePairing ν f)) := by
  change Tendsto μ l (@nhds _ (vagueTopology X) ν) ↔ _
  rw [vagueTopology, nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  rfl

end KPZ.RandomMeasure

end
