module

public import YMFlow.M1.Proofs.Hinv.Gauge
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Hinv, helper: the one-step kernel `κ_m` is equivariant under gauge transformations and symmetries
-/

public section

namespace YMFlow.M1.Hinv

open MeasureTheory

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem stepKernel_gauge (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (g : Gauge (Torus (F.side m)) N)
    (U : Field (Torus (F.side m)) (SU N)) :
    F.stepKernel m hm1 (gaugeAct g U) =
      (F.stepKernel m hm1 U).map (gaugeAct fun y => g (coarsePt (F.side_succ hm1) y)) := by
  haveI := isProbabilityMeasure_noiseLaw (N := N) (F.βs m)
  haveI : IsProbabilityMeasure (omegaLaw (F.side (m + 1))) := by
    unfold omegaLaw; infer_instance
  rw [Lib.Resolvent.stepKernel_eq, Lib.Resolvent.stepKernel_eq]
  symm
  refine Lib.Resolvent.map_mul_equivariant _ _ (gaugeAct fun y => g (coarsePt (F.side_succ hm1) y))
    (Lib.Misc.measurable_gaugeAct' _) (fun _ ζ => cGauge (fun y => g (coarsePt (F.side_succ hm1) y)) ζ)
    ((measurable_cGauge _).comp measurable_snd) (fun _ => cGauge_map hl hr _ _)
    (fun X ζ => gaugeAct_mul _ X ζ) _ _ (Lib.Resolvent.measurable_Q F m hm1 U)
    (Lib.Resolvent.measurable_Q F m hm1 _) ?_
  exact (K.Q_gauge (F.side_succ hm1) g U).symm

end YMFlow.M1.Hinv
