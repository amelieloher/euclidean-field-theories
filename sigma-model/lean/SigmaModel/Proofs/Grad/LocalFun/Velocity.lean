module

public import SigmaModel.Statements.Grad.Lift
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Compact velocity comparison
`GradCompactVelocityBound` uses the coordinate marginal of the joint law and
the two coupling error bounds in P2:L3104 and P2:L3184–3188.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad

namespace SigmaModel

theorem GradCompactVelocityBound.proof : GradCompactVelocityBound.Stmt := by
  intro g d D V E w u ν a B c α C _ _ _ _ hCoupling hGenerator hRegular x
  obtain ⟨_, hMarginal, _, _, hErrors, _⟩ := hCoupling
  obtain ⟨_, hSpin, hVelocity, _, hSpinBound, hVelocityBound, _⟩ := hErrors x
  obtain ⟨hRegularLp, hRegularBound⟩ := hRegular x
  let A := meanGenerator D V w x
  let spinError := fun z : EuclidCoords g.X d × SpinVelocity g d =>
    (z.2.1 x : Amb (d+1)) - D.q V E z.1 x
  let velocityError := fun z : EuclidCoords g.X d × SpinVelocity g d =>
    z.2.2 x - liftVelocity D V E w u z.1 x
  let residual := fun z => liftVelocity D V E w u z x - A (D.q V E z x)
  have hFst : MeasurePreserving Prod.fst ν (euclidLaw D.b (D.W V E)) :=
    ⟨measurable_fst, hMarginal⟩
  have hPullLp : MemLp (residual ∘ Prod.fst) 2 ν := by
    rw [← hMarginal] at hRegularLp
    exact (memLp_map_measure_iff hRegularLp.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hRegularLp
  have hPullNorm : euclidLp ν 2 (residual ∘ Prod.fst) =
      euclidLp (euclidLaw D.b (D.W V E)) 2 residual := by
    unfold euclidLp
    rw [eLpNorm_comp_measurePreserving hRegularLp.aestronglyMeasurable hFst]
  have hSpinLp : MemLp spinError 2 ν := hSpin
  have hVelocityLp : MemLp velocityError 2 ν := hVelocity
  have hActionLp : MemLp (A ∘ spinError) 2 ν := A.comp_memLp' hSpinLp
  have hActionNorm : euclidLp ν 2 (A ∘ spinError) ≤
      ‖A‖ * euclidLp ν 2 spinError := by
    unfold euclidLp
    rw [← ENNReal.toReal_ofReal (norm_nonneg A), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSpinLp.eLpNorm_ne_top) ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hActionLp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => A.le_opNorm (spinError z)) _
  have hDecomp : (fun z : EuclidCoords g.X d × SpinVelocity g d =>
      z.2.2 x - A (z.2.1 x : Amb (d+1))) =
      (residual ∘ Prod.fst) + velocityError - (A ∘ spinError) := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, residual, velocityError,
      spinError, map_sub]
    abel
  change MemLp (fun z => z.2.2 x - A (z.2.1 x : Amb (d+1))) 2 ν ∧
    euclidLp ν 2 (fun z => z.2.2 x - A (z.2.1 x : Amb (d+1))) ≤ _
  rw [hDecomp]
  refine ⟨(hPullLp.add hVelocityLp).sub hActionLp, ?_⟩
  have hTriangle :=
    lpNorm_sub_le (hPullLp.add hVelocityLp) (g := A ∘ spinError) (by norm_num)
  have hAdd := lpNorm_add_le hPullLp (g := velocityError) (by norm_num)
  calc
    _ ≤ (euclidLp ν 2 (residual ∘ Prod.fst) + euclidLp ν 2 velocityError) +
        euclidLp ν 2 (A ∘ spinError) :=
      hTriangle.trans (add_le_add hAdd le_rfl)
    _ ≤ (C * localScale D α V x * edgeAverage α (generator V w) (g.index x) +
        B * Real.exp (-c * D.b) * D.H a w x) +
        (B * D.H a w x) * (B * Real.exp (-c * D.b)) := by
      rw [hPullNorm]
      refine add_le_add (add_le_add hRegularBound hVelocityBound) (hActionNorm.trans ?_)
      exact mul_le_mul (hGenerator x) hSpinBound ENNReal.toReal_nonneg
        ((norm_nonneg A).trans (hGenerator x))
    _ = _ := by ring

end SigmaModel
