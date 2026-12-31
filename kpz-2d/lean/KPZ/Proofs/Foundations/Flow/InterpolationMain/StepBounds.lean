module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.MomentBounds
public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeIntegral

/-!
# Uniform errors on time steps

The filter `⊤` expresses a bound with one constant for every step. Integrating
a square-root error over a step gives the error required by the partition lemma.
-/

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

/-- Two ordered times in the interpolation interval. -/
public structure TimeStep (T : ℝ) where
  start : ℝ
  finish : ℝ
  start_nonneg : 0 ≤ start
  ordered : start ≤ finish
  finish_le : finish ≤ T

namespace TimeStep

variable {T : ℝ}

/-- The length of a time step. -/
@[expose] public def length (q : TimeStep T) : ℝ := q.finish - q.start

public theorem length_nonneg (q : TimeStep T) : 0 ≤ q.length := sub_nonneg.mpr q.ordered

public theorem length_le (q : TimeStep T) : q.length ≤ T :=
  (sub_le_self _ q.start_nonneg).trans q.finish_le

/-- The order of the local weak error. -/
@[expose] public noncomputable def errorRate (q : TimeStep T) : ℝ :=
  q.length * Real.sqrt q.length

public theorem errorRate_nonneg (q : TimeStep T) : 0 ≤ q.errorRate :=
  mul_nonneg q.length_nonneg (Real.sqrt_nonneg _)

public theorem square_le (q : TimeStep T) :
    q.length ^ 2 ≤ Real.sqrt T * q.errorRate := by
  have he := Real.sq_sqrt q.length_nonneg
  have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt q.length_le) q.errorRate_nonneg
  calc
    _ = Real.sqrt q.length * q.errorRate := by unfold errorRate; nlinarith only [he]
    _ ≤ _ := h

public theorem isBigO_square : (fun q : TimeStep T => q.length ^ 2) =O[⊤] errorRate := by
  refine isBigO_iff.2 ⟨Real.sqrt T, eventually_top.mpr fun q => ?_⟩
  simpa only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg q.errorRate_nonneg]
    using q.square_le

end TimeStep

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem MomentBound.integral_isBigO {f : I → Ω → ℝ} {a : I → ℝ}
    (h : MomentBound P f (fun i => ENNReal.ofReal (a i))) (ha : ∀ i, 0 ≤ a i) :
    (fun i => ∫ ω, f i ω ∂P) =O[⊤] a := by
  obtain ⟨C, _, hC⟩ := h.integral_norm_bound
  refine isBigO_iff.2 ⟨C, eventually_top.mpr fun i => ?_⟩
  rw [Real.norm_of_nonneg (ha i), ← ENNReal.toReal_ofReal (ha i)]
  exact (norm_integral_le_integral_norm _).trans (hC i ENNReal.ofReal_ne_top).2

public theorem MomentBound.integrable_at {f : I → Ω → ℝ} {rate : I → ℝ≥0∞}
    (h : MomentBound P f rate) {i : I} (hi : rate i ≠ ⊤) : Integrable (f i) P :=
  let ⟨_, _, hC⟩ := h.integral_norm_bound
  (hC i hi).1

public theorem MomentBound.memLp_at {f : I → Ω → ℝ} {rate : I → ℝ≥0∞}
    (h : MomentBound P f rate) {i : I} (hi : rate i ≠ ⊤) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (f i) (ENNReal.ofReal p) P :=
  let ⟨_, hC⟩ := h.2 p hp
  (hC i).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hi.lt_top)

public theorem isBigO_integral_error {T : ℝ} {f : TimeStep T → ℝ → ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ q r, r ∈ Ioc q.start q.finish →
      ‖f q r‖ ≤ C * Real.sqrt q.length) :
    (fun q => ∫ r in q.start..q.finish, f q r) =O[⊤] TimeStep.errorRate := by
  obtain ⟨C, _, hC⟩ := h
  refine isBigO_iff.2 ⟨C, eventually_top.mpr fun q => ?_⟩
  rw [Real.norm_of_nonneg q.errorRate_nonneg]
  exact (norm_step_integral q.ordered (hC q)).trans_eq (by unfold TimeStep.errorRate TimeStep.length; ring)

end KPZ.Foundations.InterpolationMain
