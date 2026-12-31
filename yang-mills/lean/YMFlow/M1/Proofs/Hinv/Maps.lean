module

public import YMFlow.M1.Proofs.Hinv.Group
public import YMFlow.Defs.Measure
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import YMFlow.Defs.Symmetry
public import YMFlow.Defs.Field
import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.Resolvent.Resolvent02

/-!
# Hinv, helper: the maps `gaugeAct g` and `Θ.pull` on the fields of a torus; the maps `ζ ↦ ζ'` of the proof
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Hinv

open MeasureTheory

variable {N : ℕ} {L : ℕ+}

theorem haarField_map_pull (hi : (haarSU N).map (·⁻¹) = haarSU N) (Θ : Sym (Torus L)) :
    (haarField L).map (Θ.pull : Field (Torus L) (SU N) → Field (Torus L) (SU N)) =
      haarField L := by
  haveI := isProbabilityMeasure_haarSU N
  exact Lib.Resolvent.pi_perm_map (haarSU N) (Lib.Resolvent.linkEquiv Θ) (Lib.Resolvent.pullTau Θ) (Lib.Resolvent.pullTau_measurable Θ) fun e => by
    unfold Lib.Resolvent.pullTau
    split_ifs
    · exact Measure.map_id
    · exact hi

end YMFlow.M1.Hinv
