/-
Copyright 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Positive locally finite measures

Locally finite positive Borel measures on locally compact second-countable Hausdorff spaces are
Radon measures and carry the vague topology (`KPZ.Defs.RandomMeasure.VagueTopology`).

Adapted from `Critical2DKPZ/RandomMeasure/Carrier.lean` (S. Armstrong, Critical2DKPZ, public Lean
library).
-/

public section

open MeasureTheory
open scoped CompactlySupported

namespace KPZ.RandomMeasure

/-- A locally finite positive measure, represented by its underlying measure and its
local-finiteness property. -/
abbrev PositiveRadonMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :=
  { μ : Measure X // IsLocallyFiniteMeasure μ }

/-- Positive locally finite Borel measures on the Euclidean plane. -/
abbrev PlaneRadonMeasure := PositiveRadonMeasure KPZ.Plane

/-- Positive locally finite Borel measures on ordered pairs of Euclidean plane points. -/
abbrev PlanePairRadonMeasure :=
  PositiveRadonMeasure (KPZ.Plane × KPZ.Plane)

namespace PositiveRadonMeasure

/-- The underlying locally finite positive measure. -/
abbrev measure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : PositiveRadonMeasure X) : Measure X := μ.1

end PositiveRadonMeasure

end KPZ.RandomMeasure

end
