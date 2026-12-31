module

public import SigmaModel.Statements.Moves.LocalTests
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# `CompactCandidateMass` (P2:L1748–1753)

One label has a set of reference mass at least `a` on which its weight is at least `κ`. By
Markov's inequality its integral is at least `κ a`; the other integrals are nonnegative.
-/

public section

open MeasureTheory

namespace SigmaModel

/-- Positive mark mass in a finite uniform mixture. P2:L1748–1753. -/
theorem CompactCandidateMass.proof : CompactCandidateMass.Stmt := by
  intro J _ _ Ω _ ν _ w hint hnonneg κ a hκ _ ⟨j, S, _, hS, hw⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have haS : a ≤ (ν j).real S :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hS
  have hj : κ * a ≤ ∫ z, w j z ∂ν j :=
    calc κ * a ≤ κ * (ν j).real {z | κ ≤ w j z} :=
          mul_le_mul_of_nonneg_left (haS.trans (measureReal_mono hw)) hκ.le
      _ ≤ ∫ z, w j z ∂ν j :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hnonneg j)) (hint j) κ
  exact hj.trans <| Finset.single_le_sum (f := fun i => ∫ z, w i z ∂ν i)
    (fun i _ => integral_nonneg (hnonneg i)) (Finset.mem_univ j)

end SigmaModel
