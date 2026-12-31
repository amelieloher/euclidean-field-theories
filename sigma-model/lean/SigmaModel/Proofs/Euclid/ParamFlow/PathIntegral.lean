module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration on compact intervals as a bounded linear operator,
for the time-integral formulation of P2:L2627–2635. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open MeasureTheory Set

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} (hT : 0 ≤ T)

/-- Primitive, based at zero, of a continuous path. -/
def pathIntegral : C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => ∫ s in 0..(t : ℝ), v (projIcc 0 T hT s),
        (intervalIntegral.continuous_primitive
          (fun a b => (v.continuous.comp continuous_projIcc).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := by
        intro v w
        ext t
        exact intervalIntegral.integral_add
          ((v.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((w.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := by
        intro r v
        ext t
        exact intervalIntegral.integral_smul r _ } T (fun v => by
    change ‖(⟨fun t => ∫ s in 0..(t : ℝ), v (projIcc 0 T hT s), _⟩ :
      C(Icc 0 T,E))‖ ≤ _
    apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg v))).mpr
    intro t
    change ‖∫ s in 0..(t : ℝ), v (projIcc 0 T hT s)‖ ≤ _
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (C := ‖v‖)
      (fun s _ => v.norm_coe_le_norm (projIcc 0 T hT s))
    rw [sub_zero, abs_of_nonneg t.2.1] at h
    exact h.trans (by nlinarith [t.2.2, norm_nonneg v]))

@[simp] theorem pathIntegral_apply (v : C(Icc 0 T,E)) (t : Icc 0 T) :
    pathIntegral hT v t = ∫ s in 0..(t : ℝ), v (projIcc 0 T hT s) := rfl

/-- The primitive agrees with the ordinary integral of any continuous extension. -/
theorem pathIntegral_of_extension (v : C(Icc 0 T,E)) (f : ℝ → E)
    (hf : ∀ t : Icc 0 T, v t = f t) (t : Icc 0 T) :
    pathIntegral hT v t = ∫ s in 0..(t : ℝ), f s := by
  rw [pathIntegral_apply]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le t.2.1]
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
  change v (projIcc 0 T hT s) = f s
  rw [projIcc_of_mem hT hs']
  exact hf ⟨s,hs'⟩

end

end SigmaModel.EuclidParamFlowTools
