module

public import KPZ.Proofs.Sec11.LimitHeights.Confinement
import KPZ.Proofs.Sec11.Kernels.Scale
import Mathlib.Topology.Order.Compact

/-! Measurability of the uniform gap from the stationary update, using the
compact confinement in Step 1 of the proof of Theorem 11.1. -/

public noncomputable section

open MeasureTheory Filter Set Metric TopologicalSpace
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

@[expose] def updateError (M u s t v : ℝ) (ω : B.Ω) : ℝ≥0∞ :=
  ⨆ (y : Plane) (_ : ‖y‖ < M), ENNReal.ofReal
    |B.heightSlice v ω y - maximum B u s t ω y|

theorem objective_continuous (u : ℝ) {s t : ℝ} (ht : B.T * s + 2 ≤ B.T * t) (ω : B.Ω) :
    Continuous (fun p : Plane × Plane => objective B u s t ω p.1 p.2) := by
  have hh : Continuous (fun xy : Plane × Plane => B.landscape η s t xy.1 xy.2 ω) :=
    (KernelEstimates.endpoint_regular B.toKernelScale η s t ht).2 ω
  have hs : Continuous (fun yx : Plane × Plane => (yx.2, yx.1)) :=
    continuous_snd.prodMk continuous_fst
  have hh' : Continuous (fun p : Plane × Plane => B.landscape η s t p.2 p.1 ω) :=
    Continuous.comp' (g := fun xy : Plane × Plane => B.landscape η s t xy.1 xy.2 ω)
      (f := fun yx : Plane × Plane => (yx.2, yx.1)) hh hs
  have hh'' : Continuous (fun p : Plane × Plane => B.heightSlice u ω p.2) :=
    (B.heightSlice u ω).continuous.comp continuous_snd
  unfold objective
  exact hh''.add hh'

private theorem objective_measurable (u : ℝ) {s t : ℝ} (ht : B.T * s + 2 ≤ B.T * t) (y x : Plane) :
    Measurable (fun ω => objective B u s t ω y x) :=
  (measurable_height_eval B u x).add ((KernelEstimates.endpoint_regular B.toKernelScale η s t ht).1 x y)

private def maxVersion (u s t : ℝ) (ω : B.Ω) (y : Plane) : ℝ :=
  objective B u s t ω y 0 +
    (⨆ x, ENNReal.ofReal (objective B u s t ω y x - objective B u s t ω y 0)).toReal

private theorem maxVersion_measurable (u : ℝ) {s t : ℝ} (ht : B.T * s + 2 ≤ B.T * t) (y : Plane) :
    Measurable (fun ω => maxVersion B u s t ω y) := by
  apply (objective_measurable B u ht y 0).add
  apply ENNReal.measurable_toReal.comp
  apply measurable_sup_continuous
  · intro x
    exact ((objective_measurable B u ht y x).sub (objective_measurable B u ht y 0)).ennreal_ofReal
  · intro ω
    have hy : Continuous (fun x : Plane => (y, x)) := continuous_const.prodMk continuous_id
    have hc := (objective_continuous B u ht ω).comp hy
    exact ENNReal.continuous_ofReal.comp (hc.sub continuous_const)

private theorem maxVersion_eq {u s t : ℝ} {ω : B.Ω} {y : Plane}
    (h : IsAttainedMax (objective B u s t ω y) (maximum B u s t ω y)) :
    maxVersion B u s t ω y = maximum B u s t ω y := by
  let f := objective B u s t ω y
  let F := maximum B u s t ω y
  obtain ⟨hb, x, hx⟩ := h
  have he : (⨆ x : Plane, ENNReal.ofReal (f x - f 0)) = ENNReal.ofReal (F - f 0) := by
    refine le_antisymm (iSup_le fun z => ENNReal.ofReal_le_ofReal (sub_le_sub_right (hb z) _)) ?_
    change f x = F at hx
    rw [← hx]
    exact le_iSup (fun x => ENNReal.ofReal (f x - f 0)) x
  change f 0 + (⨆ x : Plane, ENNReal.ofReal (f x - f 0)).toReal = F
  rw [he, ENNReal.toReal_ofReal (sub_nonneg.mpr (hb 0)), add_sub_cancel]

theorem updateError_aemeasurable {M u s t v : ℝ} (hM : 0 < M) (ht : B.T * s + 2 ≤ B.T * t)
    (hconf : ∀ᵐ ω ∂B.P, ∃ R : ℝ, ∀ y : Plane, ‖y‖ < M →
      IsAttainedMax (objective B u s t ω y) (maximum B u s t ω y) ∧
        ∀ x, objective B u s t ω y x = maximum B u s t ω y → ‖x‖ < R) :
    AEMeasurable (updateError B M u s t v) B.P := by
  let D := {y : Plane | ‖y‖ < M}
  have : Nonempty D := ⟨⟨0, by simpa [D] using hM⟩⟩
  let y (k : ℕ) := (denseSeq D k).val
  let X (ω : B.Ω) := ⨆ k : ℕ, ENNReal.ofReal
    |B.heightSlice v ω (y k) - maxVersion B u s t ω (y k)|
  have hm : Measurable X := Measurable.iSup fun k => ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp
      ((measurable_height_eval B v (y k)).sub (maxVersion_measurable B u ht (y k))))
  refine hm.aemeasurable.congr ?_
  filter_upwards [hconf] with ω hω
  obtain ⟨R, hR⟩ := hω
  let f := objective B u s t ω
  let F := maximum B u s t ω
  let Y (z : Plane) := sSup (f z '' closedBall 0 R)
  have hc : Continuous Y := (isCompact_closedBall (0 : Plane) R).continuous_sSup
    (objective_continuous B u ht ω)
  have he (z : D) : Y z = F z := by
    obtain ⟨⟨h, x, hx⟩, hball⟩ := hR z z.property
    apply IsGreatest.csSup_eq
    refine ⟨⟨x, ?_, hx⟩, ?_⟩
    · exact mem_closedBall_zero_iff.mpr (hball x hx).le
    · rintro _ ⟨w, _, rfl⟩
      exact h w
  have hr (k : ℕ) : maxVersion B u s t ω (y k) = Y (y k) :=
    (maxVersion_eq B (hR _ (denseSeq D k).property).1).trans (he (denseSeq D k)).symm
  have heq : updateError B M u s t v ω = ⨆ z : D,
      ENNReal.ofReal |B.heightSlice v ω z - Y z| := by
    rw [iSup_subtype]
    exact iSup_congr fun z => iSup_congr fun hz => by rw [he ⟨z, hz⟩]
  change X ω = _
  rw [heq]
  simp only [X, hr]
  refine le_antisymm (iSup_le fun k => le_iSup (fun z : D => ENNReal.ofReal
    |B.heightSlice v ω z - Y z|) (denseSeq D k)) (iSup_le fun z => ?_)
  have hf : Continuous (fun z : D => ENNReal.ofReal |B.heightSlice v ω z - Y z|) :=
    (ENNReal.continuous_ofReal.comp (((B.heightSlice v ω).continuous.sub hc).abs)).comp
      continuous_subtype_val
  exact (denseRange_denseSeq D).induction_on z (isClosed_le hf continuous_const)
    (fun k => le_iSup (fun k => ENNReal.ofReal |B.heightSlice v ω (y k) - Y (y k)|) k)

end KPZ.LimitHeights
