/-
Copyright 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import KPZ.Defs.RandomMeasure.VagueTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Random locally finite measures

A random positive Radon measure is a measurable map into the vague Borel space. The vague Borel
σ-algebra agrees with the σ-algebra of measure evaluations
(`KPZ.RandomMeasure.eval_eq_vague_borel`); measurability of such maps is characterized in
`KPZ.Proofs.Foundations.RandomMeasure.Random`. This file also defines the event that a
measure-valued map is locally finite, and the mass of a compact exhaustion window, which enter the
statements of the modification and tightness lemmas.

Adapted from `Critical2DKPZ/RandomMeasure/Random.lean`, `GeneralRandom.lean` and
`GeneralTightness.lean` (S. Armstrong, Critical2DKPZ, public Lean library).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.RandomMeasure

/-- A measurable positive Radon-measure-valued random variable on a general
locally compact, second-countable Hausdorff space. -/
structure RandomRadonMeasure (Ω X : Type*) [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] where
  /-- The measure at the sample `ω`. -/
  value : Ω → PositiveRadonMeasure X
  /-- The map is measurable for the Borel σ-algebra of the vague topology. -/
  measurable_value : @Measurable Ω (PositiveRadonMeasure X) inferInstance
    (@borel _ (vagueTopology X)) value

/-- The event that a random measure is locally finite. -/
def locallyFiniteEvent {Ω X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (K : CompactExhaustion X) (F : Ω → Measure X) : Set Ω :=
  {ω | ∀ n : ℕ, F ω (K n) < ∞}

/-- The mass of a compact exhaustion window, as a function on vague measure
space. -/
def vagueCompactWindowMass {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (K : CompactExhaustion X) (k : ℕ) : PositiveRadonMeasure X → ℝ≥0∞ :=
  fun μ => μ.measure (K k)

end KPZ.RandomMeasure

end
