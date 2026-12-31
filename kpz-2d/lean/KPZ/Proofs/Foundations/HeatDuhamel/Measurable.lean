module

import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
public import KPZ.Defs.StationaryLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Measurable spatial derivatives for the Duhamel estimate. The closed derivative graph
and the finite-order smoothness argument give measurability of the set of smooth functions.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Uniformity ENNReal

namespace KPZ.Foundations.HeatDuhamel

section Derivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def derivativeGraph (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (C(Plane, E) × C(Plane, Plane →L[ℝ] E)) :=
  {p | ∀ x y : Plane, p.1 (x + y) - p.1 x = ∫ t in (0 : ℝ)..1, p.2 (x + t • y) y}

omit [CompleteSpace E] in
private theorem graph_closed : IsClosed (derivativeGraph E) := by
  simp only [derivativeGraph, ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  have hc : Continuous (fun q : (C(Plane, E) × C(Plane, Plane →L[ℝ] E)) × ℝ =>
      q.1.2 (x + q.2 • y) y) := by fun_prop
  exact isClosed_eq (((continuous_eval_const _).comp continuous_fst).sub
    ((continuous_eval_const _).comp continuous_fst))
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1)

private theorem mem_graph_of_hasFDerivAt {f : C(Plane, E)} {g : C(Plane, Plane →L[ℝ] E)}
    (h : ∀ x, HasFDerivAt f (g x) x) : (f, g) ∈ derivativeGraph E := by
  intro x y
  have hline (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • y) y t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const y |>.const_add x
  have hpath (t : ℝ) : HasDerivAt (fun r : ℝ => f (x + r • y)) (g (x + t • y) y) t :=
    (h _).comp_hasDerivAt t (hline t)
  have hc : Continuous (fun t : ℝ => g (x + t • y) y) := by fun_prop
  simpa only [one_smul, zero_smul, add_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hpath t) (hc.intervalIntegrable 0 1)).symm

private theorem hasFDerivAt_of_mem_graph {f : C(Plane, E)} {g : C(Plane, Plane →L[ℝ] E)}
    (h : (f, g) ∈ derivativeGraph E) (x : Plane) : HasFDerivAt f (g x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 g.continuous.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) hδ] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  change ‖f (x + y) - f x - g x y‖ ≤ ε * ‖y‖
  have hc : Continuous (fun t : ℝ => g (x + t • y) y) := by fun_prop
  have hid : f (x + y) - f x - g x y =
      ∫ t in (0 : ℝ)..1, (g (x + t • y) - g x) y := by
    change _ = ∫ t in (0 : ℝ)..1, g (x + t • y) y - g x y
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const,
      sub_zero, one_smul]
    exact congrArg (fun w => w - g x y) (h x y)
  rw [hid]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := ε * ‖y‖)
    (f := fun t => (g (x + t • y) - g x) y) ?_
  · simpa only [sub_zero, abs_one, mul_one] using hnorm
  intro t ht
  have ht' : t ∈ Ioc (0 : ℝ) 1 := by rwa [uIoc_of_le zero_le_one] at ht
  have hty : dist (x + t • y) x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht'.2).trans_lt hy
  have hg := hclose hty
  rw [dist_eq_norm] at hg
  exact ((g (x + t • y) - g x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hg.le (norm_nonneg y))

end Derivative

theorem measurableSet_contDiff_nat (n : ℕ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    MeasurableSet[borel C(Plane, E)] {f : C(Plane, E) | ContDiff ℝ n f} := by
  induction n generalizing E with
  | zero =>
    convert (MeasurableSet.univ : MeasurableSet[borel C(Plane, E)] (univ : Set C(Plane, E))) using 1
    ext f
    exact ⟨fun _ => trivial, fun _ => contDiff_zero.2 f.continuous⟩
  | succ n ih =>
    let : MeasurableSpace C(Plane, E) := borel _
    let : MeasurableSpace C(Plane, Plane →L[ℝ] E) := borel _
    let : BorelSpace C(Plane, E) := ⟨rfl⟩
    let : BorelSpace C(Plane, Plane →L[ℝ] E) := ⟨rfl⟩
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : CompleteSpace (Plane →L[ℝ] E) := FiniteDimensional.complete ℝ _
    let : PolishSpace C(Plane, E) :=
      { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
    let : CompleteSpace C(Plane, Plane →L[ℝ] E) := inferInstance
    let : (𝓤 C(Plane, Plane →L[ℝ] E)).IsCountablyGenerated := inferInstance
    let : T0Space C(Plane, Plane →L[ℝ] E) := inferInstance
    let hmetric := @TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
      C(Plane, Plane →L[ℝ] E) inferInstance inferInstance inferInstance inferInstance
    let : PolishSpace C(Plane, Plane →L[ℝ] E) :=
      { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := hmetric }
    let : PolishSpace (derivativeGraph E) := (graph_closed (E := E)).polishSpace
    let f : derivativeGraph E → C(Plane, E) := fun q => q.1.1
    have hf : Continuous f := continuous_fst.comp continuous_subtype_val
    have hinj : Function.Injective f := by
      intro q r hqr
      apply Subtype.ext
      refine Prod.ext hqr ?_
      apply ContinuousMap.ext
      intro x
      have hq := hasFDerivAt_of_mem_graph q.2 x
      have hr := hasFDerivAt_of_mem_graph r.2 x
      rw [show q.1.1 = r.1.1 from hqr] at hq
      exact hq.fderiv.symm.trans hr.fderiv
    have he := hf.measurableEmbedding hinj
    have hm : MeasurableSet {q : derivativeGraph E | ContDiff ℝ n q.1.2} :=
      (measurable_snd.comp measurable_subtype_coe) (ih (Plane →L[ℝ] E))
    have himage := he.measurableSet_image' hm
    convert himage using 1
    ext u
    constructor
    · intro hu
      have hu' : ContDiff ℝ ((n : ℕ∞) + 1) u := by exact_mod_cast hu
      obtain ⟨hd, _, hg⟩ := contDiff_succ_iff_fderiv.1 hu'
      let g : C(Plane, Plane →L[ℝ] E) := ⟨fderiv ℝ u, hg.continuous⟩
      exact ⟨⟨(u, g), mem_graph_of_hasFDerivAt (fun x => (hd x).hasFDerivAt)⟩, hg, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hd x := hasFDerivAt_of_mem_graph q.2 x
      have heq : fderiv ℝ q.1.1 = q.1.2 := funext fun x => (hd x).fderiv
      have hg : ContDiff ℝ (n : ℕ∞) (fderiv ℝ q.1.1) := by rwa [heq]
      have h : ContDiff ℝ ((n : ℕ∞) + 1) q.1.1 :=
        contDiff_succ_iff_fderiv.2 ⟨fun x => (hd x).differentiableAt, by simp, hg⟩
      exact_mod_cast h

private theorem derivative_bundle (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    let _ : MeasurableSpace C(Plane, E) := borel _
    let _ : MeasurableSpace C(Plane, Plane →L[ℝ] E) := borel _
    ∃ D : C(Plane, E) → C(Plane, Plane →L[ℝ] E), Measurable D ∧
      ∀ f : C(Plane, E), ContDiff ℝ 1 f → ⇑(D f) = fderiv ℝ f := by
  let : MeasurableSpace C(Plane, E) := borel _
  let : MeasurableSpace C(Plane, Plane →L[ℝ] E) := borel _
  let : BorelSpace C(Plane, E) := ⟨rfl⟩
  let : BorelSpace C(Plane, Plane →L[ℝ] E) := ⟨rfl⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace (Plane →L[ℝ] E) := FiniteDimensional.complete ℝ _
  let : PolishSpace C(Plane, E) :=
    { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  let : CompleteSpace C(Plane, Plane →L[ℝ] E) := inferInstance
  let : (𝓤 C(Plane, Plane →L[ℝ] E)).IsCountablyGenerated := inferInstance
  let : T0Space C(Plane, Plane →L[ℝ] E) := inferInstance
  let hmetric := @TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
    C(Plane, Plane →L[ℝ] E) inferInstance inferInstance inferInstance inferInstance
  let : PolishSpace (derivativeGraph E) := (graph_closed (E := E)).polishSpace
  let ev : derivativeGraph E → C(Plane, E) := fun q => q.1.1
  have hev : MeasurableEmbedding ev := by
    refine (continuous_fst.comp continuous_subtype_val).measurableEmbedding ?_
    intro q r hqr
    apply Subtype.ext
    refine Prod.ext hqr ?_
    apply ContinuousMap.ext
    intro x
    have hq := hasFDerivAt_of_mem_graph q.2 x
    have hr := hasFDerivAt_of_mem_graph r.2 x
    rw [show q.1.1 = r.1.1 from hqr] at hq
    exact hq.fderiv.symm.trans hr.fderiv
  let : Nonempty (derivativeGraph E) := ⟨⟨(0, 0), by
    apply mem_graph_of_hasFDerivAt
    intro x
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : E) x⟩⟩
  refine ⟨fun f => (hev.invFun f).1.2,
    measurable_snd.comp (measurable_subtype_coe.comp hev.measurable_invFun), ?_⟩
  intro f hf
  let g : C(Plane, Plane →L[ℝ] E) := ⟨fderiv ℝ f, hf.continuous_fderiv (by norm_num)⟩
  let q : derivativeGraph E := ⟨(f,g), mem_graph_of_hasFDerivAt fun x =>
    ((hf.differentiable (by norm_num)) x).hasFDerivAt⟩
  change ⇑(hev.invFun (ev q)).1.2 = _
  rw [hev.leftInverse_invFun q]
  rfl

private theorem measurable_continuous_bundle {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : A → Plane → E} (hF : ∀ x, Measurable[_, borel E] (fun a => F a x)) :
    ∃ H : A → C(Plane, E), Measurable[_, borel C(Plane, E)] H ∧
      ∀ a, Continuous (F a) → ⇑(H a) = F a := by
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace C(Plane, E) := borel _
  let : BorelSpace C(Plane, E) := ⟨rfl⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : PolishSpace C(Plane, E) :=
    { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  let ev (h : C(Plane,E)) (i : ℕ) := h (TopologicalSpace.denseSeq Plane i)
  have he : MeasurableEmbedding ev :=
    (Measurable.of_eval fun i => ContinuousMap.measurable_eval _).measurableEmbedding
      (fun h g eq => ContinuousMap.ext fun x => congrFun
        (h.continuous.ext_on (TopologicalSpace.denseRange_denseSeq Plane) g.continuous
          (by rintro _ ⟨i, rfl⟩; exact congrFun eq i)) x)
  refine ⟨fun a => he.invFun (fun i => F a (TopologicalSpace.denseSeq Plane i)),
    he.measurable_invFun.comp (Measurable.of_eval fun i => hF _), ?_⟩
  intro a ha
  exact congrArg ContinuousMap.toFun (he.leftInverse_invFun ⟨F a, ha⟩)

theorem finiteDimensional_iterated (i : ℕ) :
    FiniteDimensional ℝ (Plane [×i]→L[ℝ] ℝ) := by
  induction i with
  | zero =>
    exact FiniteDimensional.of_injective
      (continuousMultilinearCurryFin0 ℝ Plane ℝ).toLinearEquiv.toLinearMap
      (continuousMultilinearCurryFin0 ℝ Plane ℝ).injective
  | succ i ih =>
    let : FiniteDimensional ℝ (Plane [×i]→L[ℝ] ℝ) := ih
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Plane) ℝ
    exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective

theorem measurable_iterated_bundle {A : Type*} [MeasurableSpace A] {F : A → Plane → ℝ}
    (hF : ∀ x, Measurable (fun a => F a x)) (i : ℕ) :
    ∃ H : A → C(Plane, Plane [×i]→L[ℝ] ℝ), Measurable[_, borel C(Plane, Plane [×i]→L[ℝ] ℝ)] H ∧
      ∀ a, ContDiff ℝ (i : ℕ∞) (F a) → ⇑(H a) = iteratedFDeriv ℝ i (F a) := by
  induction i with
  | zero =>
    let : FiniteDimensional ℝ (Plane [×0]→L[ℝ] ℝ) := finiteDimensional_iterated 0
    let : MeasurableSpace (Plane [×0]→L[ℝ] ℝ) := borel _
    let : BorelSpace (Plane [×0]→L[ℝ] ℝ) := ⟨rfl⟩
    obtain ⟨H, hm, he⟩ := measurable_continuous_bundle
      (F := fun a => iteratedFDeriv ℝ 0 (F a)) (fun x => by
        simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.continuous.measurable.comp (hF x))
    exact ⟨H, hm, fun a ha => he a (ha.continuous_iteratedFDeriv le_rfl)⟩
  | succ i ih =>
    obtain ⟨H, hm, he⟩ := ih
    let : FiniteDimensional ℝ (Plane [×i]→L[ℝ] ℝ) := finiteDimensional_iterated i
    obtain ⟨D, hd, hD⟩ := derivative_bundle (Plane [×i]→L[ℝ] ℝ)
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Plane) ℝ).symm
    let V : C(Plane, Plane →L[ℝ] Plane [×i]→L[ℝ] ℝ) → C(Plane, Plane [×(i+1)]→L[ℝ] ℝ) :=
      ContinuousMap.comp ⟨L, L.continuous⟩
    refine ⟨fun a => V (D (H a)), ?_, ?_⟩
    · exact (ContinuousMap.continuous_postcomp _).borel_measurable.comp (hd.comp hm)
    · intro a ha
      have hh := he a (ha.of_le (by exact_mod_cast Nat.le_succ i))
      have hc : ContDiff ℝ 1 (H a : Plane → Plane [×i]→L[ℝ] ℝ) := by
        rw [hh]
        refine (show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (iteratedFDeriv ℝ i (F a)) → ContDiff ℝ 1 (iteratedFDeriv ℝ i (F a)) by simp) ?_
        apply contDiff_succ_iff_fderiv.mpr
        exact ⟨ha.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self i), by simp,
          contDiff_zero.mpr (by
            rw [fderiv_iteratedFDeriv]
            exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Plane) ℝ).continuous.comp
              (ha.continuous_iteratedFDeriv le_rfl))⟩
      change L ∘ ⇑(D (H a)) = _
      rw [hD _ hc, hh, iteratedFDeriv_succ_eq_comp_left]

theorem measurable_height_gradient :
    Measurable (fun p : Height × Plane => gradient p.1 p.2) := by
  let : MeasurableSpace (Plane →L[ℝ] ℝ) := borel _
  let : BorelSpace (Plane →L[ℝ] ℝ) := ⟨rfl⟩
  let L := (InnerProductSpace.toDual ℝ Plane).symm
  have hf : Continuous (Function.uncurry (fun (h : Height) (x : Plane) => h x)) := by
    exact continuous_eval
  exact L.continuous.measurable.comp (measurable_fderiv_with_param ℝ hf)

theorem measurable_spatialCnNorm_repr {A : Type*} [MeasurableSpace A] {F : A → Plane → ℝ}
    (hF : ∀ x, Measurable (fun a => F a x)) (j : ℕ) :
    ∃ M : A → ℝ≥0∞, Measurable M ∧ ∀ a, ContDiff ℝ (j : ℕ∞) (F a) → M a = spatialCnNorm j (F a) := by
  classical
  have hb (i : Fin (j+1)) := measurable_iterated_bundle hF (i : ℕ)
  choose H hm he using hb
  let d := TopologicalSpace.denseSeq Plane
  let M (a : A) := ⨆ i : Fin (j+1), ⨆ n, ‖H i a (d n)‖ₑ
  refine ⟨M, Measurable.iSup fun i => Measurable.iSup fun n => ?_, fun a ha => ?_⟩
  · let : MeasurableSpace (Plane [×(i : ℕ)]→L[ℝ] ℝ) := borel _
    let : BorelSpace (Plane [×(i : ℕ)]→L[ℝ] ℝ) := ⟨rfl⟩
    let : MeasurableSpace C(Plane, Plane [×(i : ℕ)]→L[ℝ] ℝ) := borel _
    let : BorelSpace C(Plane, Plane [×(i : ℕ)]→L[ℝ] ℝ) := ⟨rfl⟩
    exact ((ContinuousMap.measurable_eval (d n)).comp (hm i)).enorm
  · unfold M spatialCnNorm
    congr 1
    funext i
    rw [he i a (ha.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt))]
    apply le_antisymm
    · exact iSup_le fun n => le_iSup (fun x => ‖iteratedFDeriv ℝ (i : ℕ) (F a) x‖ₑ) (d n)
    · apply iSup_le
      let g (x : Plane) := ‖iteratedFDeriv ℝ (i : ℕ) (F a) x‖ₑ
      have hc : Continuous g := (ha.continuous_iteratedFDeriv
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).enorm
      have hclosed : IsClosed {x | g x ≤ ⨆ n, g (d n)} := isClosed_le hc continuous_const
      have hsubset : Set.range d ⊆ {x | g x ≤ ⨆ n, g (d n)} := by
        rintro _ ⟨n, rfl⟩
        exact le_iSup (fun m => g (d m)) n
      intro x
      exact closure_minimal hsubset hclosed (by rw [(TopologicalSpace.denseRange_denseSeq Plane).closure_range]; trivial)

end KPZ.Foundations.HeatDuhamel
