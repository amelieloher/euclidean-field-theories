module

public import KPZ.Statements.Strong.Clauses.Derivative
import KPZ.Proofs.Strong.TheoremC
import KPZ.Proofs.Closed.StrongLimitDerivativeDiskCostConvergesHolds
import KPZ.Proofs.Closed.StrongLimitMaxCompositionAllTimesHolds

/-! # Paper 2, Proposition 10.6 (the derivative in a strong limit), with its last sentence

The convergence is Proposition 11.18 of the original paper (`strong_limit_derivative_disk_cost_converges_holds`).
The last sentence follows from the second identity of (e.max) with attained maxima, which holds
almost surely for all times and points at once (`strong_limit_max_composition_all_times_holds`).
-/

open MeasureTheory Filter Set

namespace KPZ.Strong

/-- The last sentence of Proposition 10.6 from the attained height update at the times of `d`. -/
theorem derivativeRateVanishes_of_heightUpdate (Z : Landscape × LimitHeight) (d : DerivativeDisk)
    (h : HasHeightUpdateAt Z.1 Z.2 d.times.1.1 d.times.1.2 d.times.2) :
    DerivativeRateVanishes Z d := by
  obtain ⟨hle, x₀, hx₀⟩ := h d.endpoint
  beta_reduce at hle hx₀
  have hrate (x : Plane) : derivativeRate Z d x = Z.2 (d.times.1.2, d.endpoint) -
      (Z.2 (d.times.1.1, x) +
        landscapeValue Z.1 d.times.1.1 d.times.1.2 d.times.2 x d.endpoint) := by
    unfold derivativeRate
    ring
  refine ⟨?_, fun x => ?_, x₀, ?_⟩
  · apply Real.sInf_nonneg
    rintro _ ⟨x, -, rfl⟩
    rw [hrate]
    linarith [hle x]
  · rw [hrate, sub_eq_zero]
    constructor
    · intro hx x'
      rw [← hx]
      exact hle x'
    · intro hx
      exact le_antisymm (hx₀.symm.le.trans (hx x₀)) (hle x)
  · rw [hrate, hx₀, sub_self]

/-- **Proposition 10.6 of paper 2**, for sequences in a window `𝔉_±(Cw)`. -/
public theorem derivativeWindow : DerivativeWindow.Stmt := by
  intro η Cw hCw Ω _ P _ Z S hS
  refine ⟨strong_limit_derivative_disk_cost_converges_holds η Cw hCw Ω P Z S hS, ?_⟩
  filter_upwards [strong_limit_max_composition_all_times_holds η Cw hCw Ω P Z ⟨S, hS⟩]
    with ω hω d
  exact derivativeRateVanishes_of_heightUpdate (Z ω) d (hω.2 _ _ _)

/-- **Proposition 10.6 of paper 2**, in units of `R_*`. -/
public theorem derivative : Derivative.Stmt := by
  intro η V _ Ω _ P _ Z S hS _
  exact derivativeWindow η (max V 1) (le_max_right _ _) Ω P Z S hS

end KPZ.Strong
