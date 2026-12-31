module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
public import KPZ.Proofs.SHF.KernelLimit.FunctionsConvex
public import KPZ.Proofs.SHF.KernelLimit.MomentsBound
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.SHF.KernelLimit.FunctionsPositive
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The gains of Lemma 2.3(c) as random continuous functions

Source: the proof of Lemma 2.3(c), `paper-shf/sections/02-setting.tex:164-168`.

On the event `goodSet Z q` (`K^{Z,b}_{s,t}(0,0) > 0` and `K^{Z,b}_{s,t}` finite at the integer points
of `ℝ⁴`), the gain `G^{Z,b}_{s,t}` is the convex function `log K + (|x|²+|y|²)/(2b)`
(`flowKernel_props_of`) plus the continuous function `gainShift q`; so it is continuous. The
measurable version `gainSlice Z q` of `ω ↦ sliceOf G^{Z,b}_{s,t}(·, ω)` is `0` off the good event.
The good event has full measure for a reference limit point (given its mean) and along the
sequence of mollified flows.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF

/-- The deterministic part of the gain:
`G = log K + (|x|²+|y|²)/(2b) - (|x|²+|y|²)/(2b) + log(2π(t-s)) + |y-x|²/(2(t-s))`. -/
@[expose] public noncomputable def gainShift (q : SmoothingTriple) (z : Plane × Plane) : ℝ :=
  -((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1)) + Real.log (2 * Real.pi * (q.1.2.2 - q.1.2.1)) +
    ‖z.2 - z.1‖ ^ 2 / (2 * (q.1.2.2 - q.1.2.1))

public theorem continuous_gainShift (q : SmoothingTriple) : Continuous (gainShift q) := by
  unfold gainShift
  fun_prop

/-- The convex part `log K^{Z,b}_{s,t}(x,y) + (|x|²+|y|²)/(2b)` of the gain. -/
@[expose] public noncomputable def convexPart {Ω : Type*} (Z : Flow Ω) (q : SmoothingTriple)
    (ω : Ω) (z : Plane × Plane) : ℝ :=
  Real.log (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω).toReal +
    (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / (2 * q.1.1)

/-- The good event: `K^{Z,b}_{s,t}(0,0) > 0` and `K^{Z,b}_{s,t}` is finite at the integer points. -/
@[expose] public def goodSet {Ω : Type*} (Z : Flow Ω) (q : SmoothingTriple) : Set Ω :=
  {ω | 0 < flowKernel Z q.1.1 q.1.2.1 q.1.2.2 0 0 ω ∧
    ∀ m : Fin 4 → ℤ, flowKernel Z q.1.1 q.1.2.1 q.1.2.2 (gridPoint m).1 (gridPoint m).2 ω < ⊤}

public theorem measurableSet_goodSet {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω}
    {q : SmoothingTriple} (hK : ∀ x y, Measurable (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y)) :
    MeasurableSet (goodSet Z q) := by
  have h : goodSet Z q = {ω | 0 < flowKernel Z q.1.1 q.1.2.1 q.1.2.2 0 0 ω} ∩
      ⋂ m : Fin 4 → ℤ, {ω | flowKernel Z q.1.1 q.1.2.1 q.1.2.2 (gridPoint m).1 (gridPoint m).2 ω < ⊤} := by
    ext ω
    simp [goodSet]
  rw [h]
  exact (measurableSet_lt measurable_const (hK 0 0)).inter
    (MeasurableSet.iInter fun m => measurableSet_lt (hK _ _) measurable_const)

section Good

variable {Ω : Type*} {Z : Flow Ω} {q : SmoothingTriple} {ω : Ω}

public theorem convexOn_convexPart (hω : ω ∈ goodSet Z q) : ConvexOn ℝ univ (convexPart Z q ω) :=
  (flowKernel_props_of Z q ω hω.1 hω.2).2

public theorem flowKernel_toReal_pos_of_good (hω : ω ∈ goodSet Z q) (x y : Plane) :
    0 < (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal :=
  have h := (flowKernel_props_of Z q ω hω.1 hω.2).1 x y
  ENNReal.toReal_pos h.1.ne' h.2.ne

/-- On the good event, the gain is the convex part plus `gainShift`. -/
public theorem flowGain_eq_of_good (hω : ω ∈ goodSet Z q) (z : Plane × Plane) :
    flowGain Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω = convexPart Z q ω z + gainShift q z := by
  have hts : 0 < q.1.2.2 - q.1.2.1 := by linarith [q.2.2, q.2.1]
  have hp := Foundations.HeightHeat.kernel_pos hts (z.2 - z.1)
  rw [flowGain, Real.log_div (flowKernel_toReal_pos_of_good hω z.1 z.2).ne' hp.ne', heatKernel,
    Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    convexPart, gainShift]
  ring

public theorem continuous_flowGain_of_good (hω : ω ∈ goodSet Z q) :
    Continuous fun z : Plane × Plane => flowGain Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω := by
  simp_rw [flowGain_eq_of_good hω]
  exact (convexOn_convexPart hω).locallyLipschitz.continuous.add (continuous_gainShift q)

end Good

public theorem sliceOf_apply {f : Plane × Plane → ℝ} (hf : Continuous f) (z : Plane × Plane) :
    sliceOf f z = f z := by
  rw [sliceOf, dite_eq_left hf]
  rfl

/-- The measurable version of `ω ↦ sliceOf G^{Z,b}_{s,t}(·, ω)`. -/
@[expose] public noncomputable def gainSlice {Ω : Type*} (Z : Flow Ω) (q : SmoothingTriple)
    (ω : Ω) : KernelSlice :=
  open Classical in
  if ω ∈ goodSet Z q then sliceOf fun z => flowGain Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω else 0

public theorem gainSlice_apply {Ω : Type*} (Z : Flow Ω) (q : SmoothingTriple) (ω : Ω)
    (z : Plane × Plane) :
    gainSlice Z q ω z = open Classical in
      if ω ∈ goodSet Z q then flowGain Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω else 0 := by
  unfold gainSlice
  split_ifs with h
  · exact sliceOf_apply (continuous_flowGain_of_good h) z
  · rfl

public theorem gainSlice_of_good {Ω : Type*} {Z : Flow Ω} {q : SmoothingTriple} {ω : Ω}
    (hω : ω ∈ goodSet Z q) :
    gainSlice Z q ω = sliceOf fun z => flowGain Z q.1.1 q.1.2.1 q.1.2.2 z.1 z.2 ω := by
  rw [gainSlice, ite_eq_left hω]

public theorem measurable_gainSlice {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω}
    {q : SmoothingTriple} (hK : ∀ x y, Measurable (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y)) :
    Measurable (gainSlice Z q) := by
  refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
  simp_rw [gainSlice_apply]
  exact Measurable.ite (measurableSet_goodSet hK) (measurable_flowGain_of (hK z.1 z.2))
    measurable_const

/-- The good event has full measure along the sequence of mollified flows. -/
public theorem ae_mem_goodSet_seqFlow (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (N : NoiseSequence) (k : ℕ) (q : SmoothingTriple) :
    ∀ᵐ ω ∂N.P k, ω ∈ goodSet (seqFlow η v N k) q := by
  have hfin := fun m : Fin 4 → ℤ =>
    ae_flowKernel_seqFlow_lt_top η v hv N k q (gridPoint m).1 (gridPoint m).2
  rw [← ae_all_iff] at hfin
  filter_upwards [hfin] with ω hω
  exact ⟨flowKernel_seqFlow_pos η v hv N k q 0 0 ω, hω⟩

/-- The good event has full measure for a reference limit point, given its mean. -/
public theorem ae_mem_goodSet_of_mean {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}
    (hM : LimitMean.Stmt) (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0))
    (hZ : IsRandomFlow Z) (hconv : FlowTendsto N.P (seqFlow η v N) P Z) (q : SmoothingTriple) :
    ∀ᵐ ω ∂P, ω ∈ goodSet Z q := by
  have hRef : IsRefLimitPoint η P Z := ⟨hZ, v, hv, hv0, N, hconv⟩
  have hmean := hM η Ω P Z hRef (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) (by linarith [q.2.2, q.2.1])
  have h00 := ae_flowKernel_toReal_pos hM hv hv0 hZ hconv q 0 0
  have hfin : ∀ m : Fin 4 → ℤ, ∀ᵐ ω ∂P, flowKernel Z q.1.1 q.1.2.1 q.1.2.2
      (gridPoint m).1 (gridPoint m).2 ω < ⊤ := fun m =>
    ae_lt_top (measurable_flowKernel_of_isRandomFlow hZ q _ _)
      (by rw [lintegral_flowKernel_of_mean q hmean]; exact ENNReal.ofReal_ne_top)
  rw [← ae_all_iff] at hfin
  filter_upwards [h00, hfin] with ω h0 hm
  exact ⟨(ENNReal.toReal_pos_iff.1 h0).1, hm⟩

end KPZ.SHF
