module

public import SigmaModel.Defs.Reflection.PeriodLemmas

/-! Positivity of the partition function for CountSlope (L7163–L7191).
-/

public section

open MeasureTheory

namespace SigmaModel

theorem quotientPartition_pos (Γ : AddSubgroup Bg.Lattice) [Finite (Bg.Lattice ⧸ Γ)] {n : ℕ}
    (hn : 0 < n) (β : ℝ) : 0 < quotientPartition Γ n β := by
  unfold quotientPartition periodPartition
  let _ := Fintype.ofFinite (Bg.Lattice ⧸ Γ)
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif (Bg.Lattice ⧸ Γ) n) := by
    unfold productUnif; infer_instance
  apply integral_exp_pos
  have hc : Continuous fun q : Config (Bg.Lattice ⧸ Γ) n =>
      Real.exp (-periodEnergy (QuotientAddGroup.mk' Γ) β q) := by
    unfold periodEnergy; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SigmaModel
