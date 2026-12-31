module

public import YMFlow.Defs.BlockAverage
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Hinv, helper: the one-link laws (Haar measure and the noise law) under conjugation and inversion
-/

@[expose] public section

namespace YMFlow.M1.Hinv

open MeasureTheory
open scoped ENNReal

variable {N : ℕ}

theorem wilsonLaw_map_invariant {L : ℕ+} (β : ℝ) (T : Field (Torus L) (SU N) → Field (Torus L) (SU N))
    (hT : Measurable T) (hhaar : (haarField L).map T = haarField L)
    (hA : ∀ U, wilsonAction (T U) = wilsonAction U) :
    (wilsonLaw L β).map T = wilsonLaw L β := by
  unfold wilsonLaw Measure.tilted
  refine Lib.Resolvent.map_withDensity_of_invariant _ T hT hhaar _ ?_ ?_
  · exact Measurable.ennreal_ofReal (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_wilsonAction N L)).neg).measurable).div_const _)
  · intro x
    simp [hA]

end YMFlow.M1.Hinv
