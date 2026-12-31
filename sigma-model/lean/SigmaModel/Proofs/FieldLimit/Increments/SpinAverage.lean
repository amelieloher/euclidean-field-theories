module

public import SigmaModel.Statements.FieldLimit.Increments
public import Mathlib.MeasureTheory.Function.Floor

/-! The finite spin average for FieldIncrements and FieldDirectGradient (L8109–L8113). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel.FieldIncrement

theorem measurable_rescaledSite (R : ℕ) (r : ℝ) : Measurable (rescaledSite R r) := by
  have hf (i : Fin 2) : Measurable fun x : E2 => ((⌊r * x i⌋ : ℤ) : ZMod R) :=
    (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact (hf 0).prodMk (hf 1)

noncomputable def siteMass (R : ℕ) (r : ℝ) (f : E2 → ℝ) (s : Site R R) : ℝ :=
  ∫ x in rescaledSite R r ⁻¹' {s}, f x

noncomputable def spinAverage {n R : ℕ} [NeZero R] (β r B : ℝ) (f : E2 → ℝ) :
    (Site R R → Amb n) →L[ℝ] Amb n :=
  ∑ s, (Real.sqrt (β / mobilityScale n β B) * siteMass R r f s) •
    ContinuousLinearMap.proj s

theorem spinAverage_eq {n R : ℕ} [NeZero R] (β r B : ℝ) {f : E2 → ℝ}
    (hf : Integrable f) (q : Config (Site R R) n) :
    spinAverage β r B f (ambient q) = fieldSpinValue β r B f q := by
  classical
  let c := Real.sqrt (β / mobilityScale n β B)
  let D (s : Site R R) := rescaledSite R r ⁻¹' {s}
  have hm (s : Site R R) : MeasurableSet (D s) :=
    measurable_rescaledSite R r (measurableSet_singleton s)
  change (∑ s : Site R R, (c * siteMass R r f s) • ContinuousLinearMap.proj s)
    (ambient q) = _
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ambient, siteMass]
  change (∑ s : Site R R, (c * ∫ x in D s, f x) • (q s : Amb n)) = _
  simp_rw [mul_comm c, ← smul_smul, ← integral_indicator (hm _), ← integral_smul_const]
  rw [← integral_finsetSum _ (fun s _ => (hf.indicator (hm s)).smul_const _)]
  unfold fieldSpinValue rescaledField
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [Finset.sum_eq_single (rescaledSite R r x)]
  · rw [Set.indicator_of_mem (show x ∈ D (rescaledSite R r x) from rfl)]
  · intro s _ hs
    rw [Set.indicator_of_notMem (show x ∉ D s from hs.symm), zero_smul]
  · simp

end SigmaModel.FieldIncrement
