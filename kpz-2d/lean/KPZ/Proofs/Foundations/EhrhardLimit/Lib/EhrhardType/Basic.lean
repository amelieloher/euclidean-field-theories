/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Definitions.IsEhrhardType
public import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Linarith

/-! Ehrhard-type laws include constants and use the strict distribution function, allowing an atom
at the lower endpoint.

Adapted from `Critical2DKPZ/EhrhardType/Basic.lean` in
https://github.com/scottnarmstrong/Critical2DKPZ.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace KPZ.Ehrhard.EhrhardType

/-- Constants are Ehrhard type, including the degenerate weak-limit case. -/
theorem isEhrhardType_dirac (c : ℝ) : IsEhrhardType (Measure.dirac c) :=
  ⟨inferInstance, Or.inl ⟨c, rfl⟩⟩

/-- The positive strict-CDF domain is an upper set, without an atomlessness assumption. -/
theorem isUpperSet_positive_strictCDF (μ : Measure ℝ) :
    IsUpperSet {a : ℝ | 0 < μ (Iio a)} := by
  intro a b hab ha
  exact ha.trans_le (measure_mono (Iio_subset_Iio hab))

/-- Consequently the domain used in the concavity definition is convex. -/
theorem convex_positive_strictCDF (μ : Measure ℝ) :
    Convex ℝ {a : ℝ | 0 < μ (Iio a)} :=
  convex_iff_ordConnected.mpr (isUpperSet_positive_strictCDF μ).ordConnected

end KPZ.Ehrhard.EhrhardType
