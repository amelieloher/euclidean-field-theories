module

public import SigmaModel.Proofs.Euclid.Heat.NoiseLaw
public import SigmaModel.Proofs.Euclid.Flow.Exists
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Pathwise restart of an additive flow, P2:L2570, L2581, L2616.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SigmaModel.EuclidHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private abbrev Path (E : Type) [TopologicalSpace E] :=
  {f : ℝ≥0 → E // Continuous f}

omit [DecidableEq ι] in
private theorem measurable_path_eval :
    Measurable (fun p : Path (EuclidCoords ι d) × ℝ => p.1.val p.2.toNNReal) := by
  let e := (MeasurableEquiv.continuousMapToFun ℝ≥0 (EuclidCoords ι d)).symm
  have h : Measurable (fun p : Path (EuclidCoords ι d) × ℝ =>
      (e p.1, p.2.toNNReal)) := e.measurable.comp measurable_fst |>.prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd)
  exact (show Measurable (fun p : C(ℝ≥0, EuclidCoords ι d) × ℝ≥0 => p.1 p.2) from
    (by fun_prop : Continuous _).measurable).comp h

private theorem path_map_eq {E Ω : Type} [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → Path E}
    (hA : Measurable A) (hB : Measurable B)
    (h : μ.map (fun ξ => (A ξ).val) = μ.map (fun ξ => (B ξ).val)) :
    μ.map A = μ.map B := by
  ext S hS
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  rw [Measure.map_apply hA (measurable_subtype_coe hU),
    Measure.map_apply hB (measurable_subtype_coe hU)]
  exact (Measure.map_apply (measurable_subtype_coe.comp hA) hU).symm.trans
    ((congrArg (fun ν : Measure (ℝ≥0 → E) => ν U) h).trans
      (Measure.map_apply (measurable_subtype_coe.comp hB) hU))

private theorem path_indep {E Ω : Type} [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → Path E}
    (h : IndepFun (fun ξ => (A ξ).val) (fun ξ => (B ξ).val) μ) : IndepFun A B μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S T hS hT
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  obtain ⟨V, hV, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
  exact h U V hU hV

/-- Local uniqueness for two solutions with matching additive forcing only on the
time interval under consideration. -/
theorem additive_integral_unique_on {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {A X Y : ℝ → E}
    {L : ℝ≥0} (hF : LipschitzWith L F) (hX : Continuous X) (hY : Continuous Y)
    {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 T, X t = A t + ∫ s in 0..t, F (X s))
    (hy : ∀ t ∈ Icc 0 T, Y t = A t + ∫ s in 0..t, F (Y s)) :
    X T = Y T := by
  have hd : Continuous (fun s => F (X s) - F (Y s)) :=
    (hF.continuous.comp hX).sub (hF.continuous.comp hY)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      X s - Y s = ∫ r in 0..s, F (X r) - F (Y r) := by
    rw [hx s hs, hy s hs, intervalIntegral.integral_sub
      (f := fun r => F (X r)) (g := fun r => F (Y r))
      ((hF.continuous.comp hX).intervalIntegrable ..)
      ((hF.continuous.comp hY).intervalIntegrable ..)]
    abel
  apply sub_eq_zero.mp
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun s => F (X s) - F (Y s)) (K := (L : ℝ)) (a := 0) (b := T)
    (hX.sub hY).continuousOn (fun s hs => ?_)
    (by change X 0 - Y 0 = 0; rw [he 0 ⟨le_rfl,hT⟩]; simp)
    (fun s _ => hF.norm_sub_le ..) T ⟨hT,le_rfl⟩
  apply (intervalIntegral.integral_hasDerivAt_right
    (hd.intervalIntegrable 0 s) hd.stronglyMeasurable.stronglyMeasurableAtFilter
    hd.continuousAt).hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
      with r hr hrT
    exact he r ⟨hs.1.trans hr, hrT.le⟩
  · exact he s ⟨hs.1, hs.2.le⟩

omit [DecidableEq ι] in
private theorem shifted_solution {F : EuclidCoords ι d → EuclidCoords ι d}
    (hF : Continuous F) {X A : ℝ → EuclidCoords ι d} (hc : Continuous X)
    (hX : ∀ t, 0 ≤ t → X t = A t + ∫ r in 0..t, F (X r))
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
    X (s+t) = X s + (A (s+t) - A s) + ∫ r in 0..t, F (X (s+r)) := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hF.comp hc).intervalIntegrable 0 s) ((hF.comp hc).intervalIntegrable s (s+t))
  rw [intervalIntegral.integral_comp_add_left (fun r => F (X r)) s]
  simp only [add_zero]
  change (∫ r in 0..s, F (X r)) + (∫ r in s..s+t, F (X r)) =
    (∫ r in 0..s+t, F (X r)) at h
  rw [hX (s+t) (by linarith), hX s hs, ← h]
  abel

private structure SolutionMap (W : EuclidCoords ι d → ℝ) where
  run : Path (EuclidCoords ι d) → EuclidCoords ι d → ℝ → EuclidCoords ι d
  measurable_run : Measurable (fun p :
    Path (EuclidCoords ι d) × EuclidCoords ι d × ℝ => run p.1 p.2.1 p.2.2)
  continuous_run : ∀ p z, Continuous (run p z)
  equation : ∀ p z t, 0 ≤ t →
    run p z t = z + p.val t.toNNReal - ∫ r in 0..t, euclidGrad W (run p z r)

private theorem solution_map_exists {γ : ℝ} {W : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) : Nonempty (SolutionMap W) := by
  obtain ⟨L,hL⟩ := EuclidFlowTools.grad_lipschitz hW
  let A (p : Path (EuclidCoords ι d) × EuclidCoords ι d) (t : ℝ) :=
    p.2 + p.1.val t.toNNReal
  have ha p : Continuous (A p) := continuous_const.add
    (p.1.property.comp continuous_real_toNNReal)
  have hm : Measurable (Function.uncurry A) :=
    (measurable_snd.comp measurable_fst).add
      (measurable_path_eval.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨Y,hYm,hYc,hYe⟩ :=
    EuclidFlowTools.measurable_additive_integral_solution hL.neg ha hm
  refine ⟨⟨fun p z t => Y (p,z) t, ?_, fun p z => hYc (p,z), ?_⟩⟩
  · exact hYm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  · intro p z t ht
    simpa [A, intervalIntegral.integral_neg, sub_eq_add_neg] using hYe (p,z) t ht

private theorem map_eval_measurable {W : EuclidCoords ι d → ℝ}
    (Y : SolutionMap W) (t : ℝ) :
    Measurable (fun p : EuclidCoords ι d × Path (EuclidCoords ι d) => Y.run p.2 p.1 t) :=
  Y.measurable_run.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))

private structure NoisePaths (N : EuclidNoise ι d) (s : ℝ≥0) where
  full : N.Ω → Path (EuclidCoords ι d)
  past : N.Ω → Path (EuclidCoords ι d)
  future : N.Ω → Path (EuclidCoords ι d)
  full_eq : ∀ ξ (r : ℝ≥0), (full ξ).val r = N.path ξ r
  past_eq : ∀ ξ (r : ℝ≥0), (past ξ).val r = N.path ξ (min r s)
  future_eq : ∀ ξ (r : ℝ≥0), (future ξ).val r = N.path ξ (s+r : ℝ≥0) - N.path ξ s

private def noisePaths {b : ℝ} {N : EuclidNoise ι d} (hN : N.IsBrownian b) (s : ℝ≥0) :
    NoisePaths N s where
  full ξ := ⟨fun r => N.path ξ r, (hN.2.2.1 ξ).1.comp continuous_subtype_val⟩
  past ξ := ⟨fun r => N.path ξ (min r s), (hN.2.2.1 ξ).1.comp
    (continuous_subtype_val.comp (continuous_id.min continuous_const))⟩
  future ξ := ⟨fun r => N.path ξ (s+r : ℝ≥0) - N.path ξ s,
    ((hN.2.2.1 ξ).1.comp (show Continuous (fun r : ℝ≥0 => (s+r : ℝ≥0).val) from
      by rw [show (fun r : ℝ≥0 => (s+r : ℝ≥0).val) =
        (fun r : ℝ≥0 => (s : ℝ) + (r : ℝ)) from rfl]; fun_prop)).sub
      continuous_const⟩
  full_eq _ _ := rfl
  past_eq _ _ := rfl
  future_eq _ _ := rfl

private theorem paths_measurable {b : ℝ} {N : EuclidNoise ι d} (hN : N.IsBrownian b)
    {s : ℝ≥0} (Q : NoisePaths N s) :
    letI := N.space
    Measurable Q.full ∧ Measurable Q.past ∧ Measurable Q.future := by
  let _ := N.space
  refine ⟨?_,?_,?_⟩
  · apply Measurable.subtype_mk
    exact Measurable.of_eval fun r => by simpa only [Q.full_eq] using noise_eval_measurable hN r
  · apply Measurable.subtype_mk
    exact Measurable.of_eval fun r => by
      simpa only [Q.past_eq] using noise_eval_measurable hN (min r s)
  · apply Measurable.subtype_mk
    exact Measurable.of_eval fun r => by
      simp only [Q.future_eq]
      exact (noise_eval_measurable hN (s+r : ℝ≥0)).sub (noise_eval_measurable hN s)

private theorem path_restart_laws {b : ℝ} {N : EuclidNoise ι d} (hN : N.IsBrownian b)
    {s : ℝ≥0} (Q : NoisePaths N s) :
    letI := N.space
    N.law.map Q.future = N.law.map Q.full ∧ IndepFun Q.past Q.future N.law := by
  let _ := N.space
  obtain ⟨hf, hp, hz⟩ := paths_measurable hN Q
  refine ⟨path_map_eq hz hf ?_, path_indep ?_⟩
  · simp_rw [funext (Q.future_eq _), funext (Q.full_eq _)]
    exact noise_shift_law hN s
  · simp_rw [funext (Q.past_eq _), funext (Q.future_eq _)]
    exact noise_past_future_indep hN s

private theorem flow_full {γ : ℝ} {N : EuclidNoise ι d}
    {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    (Y : SolutionMap W) {s : ℝ≥0} (Q : NoisePaths N s) (ξ : N.Ω)
    (z : EuclidCoords ι d) (t : ℝ) (ht : 0 ≤ t) :
    X ξ z t = Y.run (Q.full ξ) z t := by
  obtain ⟨L,hL⟩ := EuclidFlowTools.grad_lipschitz hW
  apply EuclidFlowTools.additive_integral_unique (F := -euclidGrad W)
    (A := fun u => z + N.path ξ u) hL.neg (hX.2 ξ z).1
    (Y.continuous_run _ _) _ _ t ht
  · intro u hu
    simpa [intervalIntegral.integral_neg, sub_eq_add_neg] using (hX.2 ξ z).2 u hu
  · intro u hu
    simpa [Q.full_eq, Real.coe_toNNReal u hu, intervalIntegral.integral_neg, sub_eq_add_neg]
      using Y.equation (Q.full ξ) z u hu

private theorem flow_past {γ : ℝ} {N : EuclidNoise ι d}
    {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    (Y : SolutionMap W) {s : ℝ≥0} (Q : NoisePaths N s) (ξ : N.Ω) (z : EuclidCoords ι d) :
    X ξ z s = Y.run (Q.past ξ) z s := by
  obtain ⟨L,hL⟩ := EuclidFlowTools.grad_lipschitz hW
  apply additive_integral_unique_on (F := -euclidGrad W) (A := fun u => z + N.path ξ u)
    hL.neg (hX.2 ξ z).1 (Y.continuous_run _ _) s.coe_nonneg
  · intro u hu
    simpa [intervalIntegral.integral_neg, sub_eq_add_neg] using (hX.2 ξ z).2 u hu.1
  · intro u hu
    simpa [Q.past_eq, min_eq_left hu.2, Real.coe_toNNReal u hu.1,
      intervalIntegral.integral_neg, sub_eq_add_neg] using Y.equation (Q.past ξ) z u hu.1

private theorem flow_future {γ : ℝ} {N : EuclidNoise ι d}
    {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    (Y : SolutionMap W) {s : ℝ≥0} (Q : NoisePaths N s) (ξ : N.Ω)
    (z : EuclidCoords ι d) (t : ℝ) (ht : 0 ≤ t) :
    X ξ z (s+t) = Y.run (Q.future ξ) (X ξ z s) t := by
  obtain ⟨L,hL⟩ := EuclidFlowTools.grad_lipschitz hW
  let A (u : ℝ) := z + N.path ξ u
  apply EuclidFlowTools.additive_integral_unique (F := -euclidGrad W)
    (A := fun u => X ξ z s + (N.path ξ (s+u) - N.path ξ s))
    hL.neg ((hX.2 ξ z).1.comp (continuous_const.add continuous_id))
    (Y.continuous_run _ _) _ _ t ht
  · intro u hu
    have he (v : ℝ) (hv : 0 ≤ v) :
        X ξ z v = A v + ∫ r in 0..v, (-euclidGrad W) (X ξ z r) := by
      simpa [A, intervalIntegral.integral_neg, sub_eq_add_neg] using (hX.2 ξ z).2 v hv
    have h := shifted_solution hL.neg.continuous (hX.2 ξ z).1 he s.coe_nonneg u hu
    rw [show A (s+u) - A s = N.path ξ (s+u) - N.path ξ s by dsimp [A]; abel] at h
    exact h
  · intro u hu
    simpa [Q.future_eq, Real.coe_toNNReal u hu, NNReal.coe_add,
      intervalIntegral.integral_neg, sub_eq_add_neg] using
        Y.equation (Q.future ξ) (X ξ z s) u hu

/-- The flow at time s+t has the law of the flow restarted from its state at
time s, with independent noise. -/
theorem flow_restart_law {γ b : ℝ} {N : EuclidNoise ι d}
    {W : EuclidCoords ι d → ℝ} {X : EuclidFlow N}
    (hW : EuclidPotential W γ) (hN : N.IsBrownian b) (hX : X.IsSolution N W)
    (z : EuclidCoords ι d) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    letI := N.space
    N.law.map (fun ξ => X ξ z (s+t)) =
      (N.law.prod N.law).map (fun p => X p.2 (X p.1 z s) t) := by
  let _ := N.space
  have _ := hN.1
  obtain ⟨Y⟩ := solution_map_exists hW
  let s' : ℝ≥0 := ⟨s,hs⟩
  let Q := noisePaths hN s'
  obtain ⟨hmF,hmP,hmZ⟩ := paths_measurable hN Q
  obtain ⟨hshift,hindep⟩ := path_restart_laws hN Q
  let U ξ := X ξ z s
  let R (p : EuclidCoords ι d × Path (EuclidCoords ι d)) := Y.run p.2 p.1 t
  have hmU : Measurable U := hX.1.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hmR : Measurable R := map_eval_measurable Y t
  have hi : IndepFun U Q.future N.law := by
    have hm : Measurable (fun p : Path (EuclidCoords ι d) => Y.run p z s) :=
      Y.measurable_run.comp (measurable_id.prodMk
        (measurable_const.prodMk measurable_const))
    have h := hindep.comp hm measurable_id
    have he : (fun p => Y.run p z s) ∘ Q.past = U := by
      funext ξ
      exact (flow_past hW hX Y Q ξ z).symm
    rwa [he, Function.id_comp] at h
  have hj := hi.map_prod_eq_prod_map_map hmU.aemeasurable hmZ.aemeasurable
  rw [hshift, Measure.map_prod_map _ _ hmU hmF] at hj
  change _ = (N.law.prod N.law).map (fun p => (U p.1, Q.full p.2)) at hj
  have hmPair : Measurable (fun ξ => (U ξ, Q.future ξ)) := hmU.prodMk hmZ
  have hmProd : Measurable (fun p : N.Ω × N.Ω => (U p.1, Q.full p.2)) :=
    (hmU.comp measurable_fst).prodMk (hmF.comp measurable_snd)
  have he := congrArg (Measure.map R) hj
  rw [Measure.map_map hmR hmPair, Measure.map_map hmR hmProd] at he
  have hleft (ξ : N.Ω) : R (U ξ,Q.future ξ) = X ξ z (s+t) :=
    (flow_future hW hX Y Q ξ z t ht).symm
  have hright (p : N.Ω × N.Ω) : R (U p.1,Q.full p.2) = X p.2 (X p.1 z s) t :=
    (flow_full hW hX Y Q p.2 (U p.1) t ht).symm
  change N.law.map (fun ξ => R (U ξ,Q.future ξ)) =
    (N.law.prod N.law).map (fun p => R (U p.1,Q.full p.2)) at he
  simpa only [hleft, hright] using he

end SigmaModel.EuclidHeatTools
