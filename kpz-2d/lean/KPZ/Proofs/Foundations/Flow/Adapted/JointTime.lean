module

public import KPZ.Statements.Foundations.Adapted
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import KPZ.Proofs.Common.Profile

/-!
# Joint measurability in the end time

The covariance formula controls the change of a profile when its end time varies.
Integration against the standard bridge and evaluation on a countable dense set
then give joint measurability of the kernel and the flow.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology unitInterval

namespace KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}

/-- The exponential weight is jointly measurable in the end time, path and sample. -/
public theorem measurable_weight_endTime (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) :
    Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc s p.1.1) p.1.2 p.2) := by
  have h : Measurable (fun p : (ℝ × Path) × Ω => ξ (pathProfile η d v l (Icc s p.1.1) p.1.2) p.2) := hξ.comp
    (((KPZ.continuous_time_profile (η := η) hd hv hl s).measurable.comp measurable_fst).prodMk
      (measurable_snd (α := ℝ × Path) (β := Ω)))
  have hL : Measurable (fun p : (ℝ × Path) × Ω => max (p.1.1 - s) 0) :=
    (measurable_fst.fst.sub_const s).max measurable_const
  simpa only [weight, ← measureReal_def, Real.volume_real_Icc, Pi.sub_apply] using
    (h.sub ((hL.const_mul (pairPotential η d v 0)).div_const 2)).exp

private theorem measurable_bridge_endTime (s : ℝ) :
    Measurable (fun p : (ℝ × Plane × Plane) × C(unitInterval, Plane) =>
      bridgePath s p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro r
  let θ (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one ((r - s) / (t - s))
  have ht : Measurable (fun p : (ℝ × Plane × Plane) × C(unitInterval, Plane) => p.1.1) :=
    measurable_fst.fst
  have hθ : Measurable (fun p : (ℝ × Plane × Plane) × C(unitInterval, Plane) => θ p.1.1) :=
    continuous_projIcc.measurable.comp (measurable_const.div (ht.sub_const s))
  have hx : Measurable (fun p : (ℝ × Plane × Plane) × C(unitInterval, Plane) => p.1.2.1) :=
    measurable_fst.snd.fst
  have hy : Measurable (fun p : (ℝ × Plane × Plane) × C(unitInterval, Plane) => p.1.2.2) :=
    measurable_fst.snd.snd
  have hb : Measurable (fun p : (ℝ × Plane × Plane) × C(unitInterval, Plane) => p.2 (θ p.1.1)) :=
    (continuous_eval.measurable).comp (measurable_snd.prodMk hθ)
  exact (hx.add ((measurable_subtype_coe.comp hθ).smul (hy.sub hx))).add
    ((ht.sub_const s).sqrt.smul hb)

omit [MeasurableSpace Ω] in
private theorem kernel_endTime_eq (s t : ℝ) (x y : Plane) (ω : Ω)
    (hw : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (Icc s t) X ω))) :
    transitionKernel η d v ξ (Icc s t) s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        ∫⁻ b, ENNReal.ofReal (weight η d v ξ (Icc s t) (bridgePath s t x y b) ω) ∂stdBridge := by
  have hparam : Measurable (fun b : C(unitInterval, Plane) => ((t, x, y), b)) :=
    measurable_const.prodMk measurable_id
  have hb : Measurable (bridgePath s t x y) :=
    (measurable_bridge_endTime s).comp (f := fun b => ((t, x, y), b)) hparam
  simp only [transitionKernel, inter_self, bridge]
  exact congrArg (ENNReal.ofReal (heatKernel (t - s) (y - x)) * ·) (lintegral_map hw hb)

private theorem measurable_kernel_endTime (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s : ℝ) :
    Measurable (fun p : (ℝ × Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s p.1.1) s p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let A := (ℝ × Plane × Plane) × Ω
  have hb : Measurable (fun q : A × C(unitInterval, Plane) =>
      bridgePath s q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2) :=
    (measurable_bridge_endTime s).comp
      (f := fun q : A × C(unitInterval, Plane) => (q.1.1, q.2))
      (measurable_fst.fst.prodMk measurable_snd)
  have hw := measurable_weight_endTime (η := η) hd hv hl hξ s
  have hi : Measurable (fun q : A × C(unitInterval, Plane) => ENNReal.ofReal
      (weight η d v ξ (Icc s q.1.1.1)
        (bridgePath s q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2) q.1.2)) :=
    (hw.comp (f := fun q : A × C(unitInterval, Plane) =>
      ((q.1.1.1, bridgePath s q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2), q.1.2))
      ((measurable_fst.fst.fst.prodMk hb).prodMk measurable_fst.snd)).ennreal_ofReal
  have hk : Measurable (fun p : A => ENNReal.ofReal (heatKernel (p.1.1 - s) (p.1.2.2 - p.1.2.1))) := by
    unfold heatKernel
    fun_prop
  have hlint := hi.lintegral_prod_right' (ν := stdBridge)
  have he : (fun p : A => transitionKernel η d v ξ (Icc s p.1.1) s p.1.1 p.1.2.1 p.1.2.2 p.2) =
      fun p => ENNReal.ofReal (heatKernel (p.1.1 - s) (p.1.2.2 - p.1.2.1)) *
        ∫⁻ b, ENNReal.ofReal (weight η d v ξ (Icc s p.1.1)
          (bridgePath s p.1.1 p.1.2.1 p.1.2.2 b) p.2) ∂stdBridge := by
    funext p
    have hparam : Measurable (fun X : Path => ((p.1.1, X), p.2)) :=
      (measurable_const.prodMk measurable_id).prodMk measurable_const
    exact kernel_endTime_eq s p.1.1 p.1.2.1 p.1.2.2 p.2 (hw.comp hparam).ennreal_ofReal
  rw [he]
  exact hk.mul hlint

private theorem measurable_height_of_eval {A : Type*} [MeasurableSpace A] {f : A → Plane → ℝ}
    (hf : ∀ y, Measurable (fun a => f a y)) :
    Measurable (fun a => toHeight (f a)) := by
  classical
  let ev (h : Height) (i : ℕ) := h (denseSeq Plane i)
  have he : MeasurableEmbedding ev :=
    (Measurable.of_eval fun i => ContinuousMap.measurable_eval (denseSeq Plane i)).measurableEmbedding
      (fun h g hEq => ContinuousMap.ext fun y => congrFun
        (h.continuous.ext_on (denseRange_denseSeq Plane) g.continuous
          (by rintro _ ⟨i, rfl⟩; exact congrFun hEq i)) y)
  let F (a : A) (i : ℕ) := f a (denseSeq Plane i)
  have hF : Measurable F := Measurable.of_eval fun i => hf _
  apply he.measurable_comp_iff.mp
  have heq : ev ∘ (fun a => toHeight (f a)) = (F ⁻¹' range ev).indicator F := by
    funext a
    by_cases ha : ∃ h : Height, ∀ i, h (denseSeq Plane i) = f a (denseSeq Plane i)
    · rw [indicator_of_mem (show a ∈ F ⁻¹' range ev from ⟨ha.choose, funext ha.choose_spec⟩)]
      exact congrArg ev (dite_eq_left ha) |>.trans (funext ha.choose_spec)
    · rw [indicator_of_notMem (show a ∉ F ⁻¹' range ev from
        fun ⟨g, hg⟩ => ha ⟨g, congrFun hg⟩)]
      exact congrArg ev (dite_eq_right ha)
  rw [heq]
  exact hF.indicator (hF he.measurableSet_range)

private theorem measurable_flow_endTime (s : ℝ)
    (hk : Measurable (fun p : (ℝ × Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s p.1.1) s p.1.1 p.1.2.1 p.1.2.2 p.2)) :
    Measurable (fun p : (Ici s × Height) × Ω => flow η d v ξ s p.1.1 p.1.2 p.2) := by
  apply measurable_height_of_eval
  intro y
  have ht : Measurable (fun p : (Ici s × Height) × Ω => (p.1.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst.fst
  have hh : Measurable (fun p : (Ici s × Height) × Ω => p.1.2) := measurable_fst.snd
  have hi : Measurable (fun q : ((Ici s × Height) × Ω) × Plane =>
      transitionKernel η d v ξ (Icc s q.1.1.1) s q.1.1.1 q.2 y q.1.2 *
        ENNReal.ofReal (Real.exp (q.1.1.2 q.2))) :=
    (hk.comp (((ht.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)).prodMk
      measurable_fst.snd)).mul
      ((continuous_eval.measurable.comp ((hh.comp measurable_fst).prodMk
        measurable_snd)).exp.ennreal_ofReal)
  exact (hi.lintegral_prod_right'.ennreal_toReal.log).ite
    (ht measurableSet_Ioi) ((ContinuousMap.measurable_eval y).comp hh)

public theorem jointTime : JointTime.Stmt := by
  intro η d v l hd hv hdl Ω _ ξ hξ s
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hk := measurable_kernel_endTime (η := η) hd hv hl hξ s
  refine ⟨measurable_weight_endTime hd hv hl hξ s, ?_, measurable_flow_endTime s hk⟩
  have he : Measurable (fun p : (Ioi s × Plane × Plane) × Ω =>
      (((p.1.1 : ℝ), p.1.2), p.2)) :=
    ((measurable_subtype_coe.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      measurable_snd
  exact hk.comp (f := fun p : (Ioi s × Plane × Plane) × Ω => (((p.1.1 : ℝ), p.1.2), p.2)) he

end KPZ.Foundations
