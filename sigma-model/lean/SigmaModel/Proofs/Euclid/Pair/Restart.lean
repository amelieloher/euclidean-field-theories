module

public import SigmaModel.Proofs.Euclid.Heat.Restart
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Restart law for two potentials with the same noise
EuclidPairExists, P2:L2570. Adapted from an earlier formalization,
`SigmaModel/Proofs/Euclid/VectorHeat/PairRestart.lean`, for two different drifts.

-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.EuclidPair

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private abbrev Path (E : Type) [TopologicalSpace E] := {f : ℝ≥0 → E // Continuous f}

private structure PathFlow (W : EuclidCoords ι d → ℝ) where
  run : Path (EuclidCoords ι d) → EuclidCoords ι d → ℝ → EuclidCoords ι d
  measurable_run : Measurable (fun p :
    Path (EuclidCoords ι d) × EuclidCoords ι d × ℝ => run p.1 p.2.1 p.2.2)
  continuous_run : ∀ p z, Continuous (run p z)
  equation : ∀ p z t, 0 ≤ t →
    run p z t = z + p.val t.toNNReal - ∫ r in 0..t, euclidGrad W (run p z r)

private theorem path_flow_exists {γ : ℝ} {W : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) : Nonempty (PathFlow W) := by
  obtain ⟨L, hL⟩ := EuclidFlowTools.grad_lipschitz hW
  let A (p : Path (EuclidCoords ι d) × EuclidCoords ι d) (t : ℝ) :=
    p.2 + p.1.val t.toNNReal
  have ha p : Continuous (A p) := continuous_const.add
    (p.1.property.comp continuous_real_toNNReal)
  let e := (MeasurableEquiv.continuousMapToFun ℝ≥0 (EuclidCoords ι d)).symm
  have hmev : Measurable (fun p : Path (EuclidCoords ι d) × ℝ => p.1.val p.2.toNNReal) := by
    have h : Measurable (fun p : Path (EuclidCoords ι d) × ℝ =>
        (e p.1, p.2.toNNReal)) :=
      (e.measurable.comp measurable_fst).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd)
    exact (show Measurable (fun p : C(ℝ≥0, EuclidCoords ι d) × ℝ≥0 => p.1 p.2) from
      (by fun_prop : Continuous _).measurable).comp h
  have hm : Measurable (Function.uncurry A) :=
    (measurable_snd.comp measurable_fst).add
      (hmev.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨Y,hYm,hYc,hYe⟩ := EuclidFlowTools.measurable_additive_integral_solution hL.neg ha hm
  refine ⟨⟨fun p z t => Y (p,z) t, ?_, fun p z => hYc (p,z), ?_⟩⟩
  · exact hYm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  · intro p z t ht
    simpa [A, intervalIntegral.integral_neg, sub_eq_add_neg] using hYe (p,z) t ht

private theorem path_flow_agrees {γ : ℝ} {W : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) (Y : PathFlow W) (p : Path (EuclidCoords ι d))
    (z : EuclidCoords ι d) (U : ℝ → EuclidCoords ι d) (hU : Continuous U)
    {T : ℝ} (hT : 0 ≤ T) (he : ∀ t ∈ Icc 0 T,
      U t = z + p.val t.toNNReal - ∫ r in 0..t, euclidGrad W (U r)) :
    U T = Y.run p z T := by
  obtain ⟨L,hL⟩ := EuclidFlowTools.grad_lipschitz hW
  apply EuclidHeatTools.additive_integral_unique_on (F := -euclidGrad W)
    (A := fun t => z + p.val t.toNNReal) hL.neg hU (Y.continuous_run p z) hT
  · intro t ht
    simpa [intervalIntegral.integral_neg, sub_eq_add_neg] using he t ht
  · intro t ht
    simpa [intervalIntegral.integral_neg, sub_eq_add_neg] using Y.equation p z t ht.1

private theorem lift_path_law {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] {μ : Measure Ω} {p q : Ω → Path E}
    (hp : Measurable p) (hq : Measurable q)
    (h : μ.map (fun ξ => (p ξ).val) = μ.map (fun ξ => (q ξ).val)) :
    μ.map p = μ.map q := by
  ext S hS
  obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  rw [Measure.map_apply hp (measurable_subtype_coe hU),
    Measure.map_apply hq (measurable_subtype_coe hU)]
  exact (Measure.map_apply (measurable_subtype_coe.comp hp) hU).symm.trans
    ((congrArg (fun ν : Measure (ℝ≥0 → E) => ν U) h).trans
      (Measure.map_apply (measurable_subtype_coe.comp hq) hU))

private theorem lift_path_indep {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] {μ : Measure Ω} {p q : Ω → Path E}
    (h : IndepFun (fun ξ => (p ξ).val) (fun ξ => (q ξ).val) μ) :
    IndepFun p q μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S T hS hT
  obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
  exact h U V hU hV

private theorem shifted_flow_equation {N : EuclidNoise ι d}
    {W : EuclidCoords ι d → ℝ} {γ : ℝ} {X : EuclidFlow N}
    (hW : EuclidPotential W γ) (hX : X.IsSolution N W) (ξ : N.Ω)
    (z : EuclidCoords ι d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X ξ z (s+t) = X ξ z s + (N.path ξ (s+t) - N.path ξ s) -
      ∫ r in 0..t, euclidGrad W (X ξ z (s+r)) := by
  have hc := (EuclidFlowTools.contDiff_grad hW.2.1).continuous.comp (hX.2 ξ z).1
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (s+t))
  rw [intervalIntegral.integral_comp_add_left (fun r => euclidGrad W (X ξ z r)) s]
  simp only [add_zero]
  change (∫ r in 0..s, euclidGrad W (X ξ z r)) +
    (∫ r in s..s+t, euclidGrad W (X ξ z r)) =
    ∫ r in 0..s+t, euclidGrad W (X ξ z r) at h
  rw [(hX.2 ξ z).2 (s+t) (add_nonneg hs ht), (hX.2 ξ z).2 s hs, ← h]
  abel

/-- Joint restart law for two synchronous trajectories with different drifts. -/
theorem pair_restart_law {γ b : ℝ} {N : EuclidNoise ι d}
    {W V : EuclidCoords ι d → ℝ} {X Y : EuclidFlow N}
    (hW : EuclidPotential W γ) (hV : EuclidPotential V γ)
    (hN : N.IsBrownian b) (hX : X.IsSolution N W) (hY : Y.IsSolution N V)
    (z v : EuclidCoords ι d) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    letI := N.space
    N.law.map (fun ξ => (X ξ z (s+t), Y ξ v (s+t))) =
      (N.law.prod N.law).map (fun p => (X p.2 (X p.1 z s) t, Y p.2 (Y p.1 v s) t)) := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  obtain ⟨A⟩ := path_flow_exists hW
  obtain ⟨B⟩ := path_flow_exists hV
  let S : ℝ≥0 := ⟨s,hs⟩
  let P : N.Ω → Path (EuclidCoords ι d) := fun ξ =>
    ⟨fun r => N.path ξ (min r S), (hN.2.2.1 ξ).1.comp
      (continuous_subtype_val.comp (continuous_id.min continuous_const))⟩
  let F : N.Ω → Path (EuclidCoords ι d) := fun ξ =>
    ⟨fun r => N.path ξ (S+r : ℝ≥0) - N.path ξ s,
      ((hN.2.2.1 ξ).1.comp (show Continuous (fun r : ℝ≥0 => (S+r : ℝ≥0).val) from
        by change Continuous (fun r : ℝ≥0 => (S : ℝ) + (r : ℝ)); fun_prop)).sub
        continuous_const⟩
  let Z : N.Ω → Path (EuclidCoords ι d) := fun ξ =>
    ⟨fun r => N.path ξ r, (hN.2.2.1 ξ).1.comp continuous_subtype_val⟩
  have hmP : Measurable P := Measurable.subtype_mk
    (Measurable.of_eval fun r : ℝ≥0 => EuclidHeatTools.noise_eval_measurable hN (min r S))
  have hmF : Measurable F := Measurable.subtype_mk
    (Measurable.of_eval fun r => (EuclidHeatTools.noise_eval_measurable hN (S+r : ℝ≥0)).sub
      (EuclidHeatTools.noise_eval_measurable hN s))
  have hmZ : Measurable Z := Measurable.subtype_mk
    (Measurable.of_eval fun r : ℝ≥0 => EuclidHeatTools.noise_eval_measurable hN r)
  have heq : N.law.map F = N.law.map Z :=
    lift_path_law hmF hmZ (EuclidHeatTools.noise_shift_law hN S)
  have hind : IndepFun P F N.law :=
    lift_path_indep (EuclidHeatTools.noise_past_future_indep hN S)
  let U ξ := (X ξ z s, Y ξ v s)
  have hU : Measurable U :=
    (hX.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).prodMk
      (hY.1.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  have hp (Q : EuclidCoords ι d → ℝ) (hQ : EuclidPotential Q γ)
      (J : EuclidFlow N) (hJ : J.IsSolution N Q) (C : PathFlow Q)
      (ξ : N.Ω) (w : EuclidCoords ι d) : J ξ w s = C.run (P ξ) w s := by
    apply path_flow_agrees hQ C (P ξ) w (J ξ w) (hJ.2 ξ w).1 hs
    intro r hr
    have hmin : min r.toNNReal S = r.toNNReal := min_eq_left (by
      exact_mod_cast (show (r.toNNReal : ℝ) ≤ s by rw [Real.coe_toNNReal r hr.1]; exact hr.2))
    simpa only [P, NNReal.coe_min, Real.coe_toNNReal r hr.1,
      show (S : ℝ) = s from rfl, min_eq_left hr.2] using (hJ.2 ξ w).2 r hr.1
  have hf (Q : EuclidCoords ι d → ℝ) (hQ : EuclidPotential Q γ)
      (J : EuclidFlow N) (hJ : J.IsSolution N Q) (C : PathFlow Q)
      (ξ : N.Ω) (w : EuclidCoords ι d) :
      J ξ w (s+t) = C.run (F ξ) (J ξ w s) t := by
    apply path_flow_agrees hQ C (F ξ) (J ξ w s) (fun r => J ξ w (s+r))
      ((hJ.2 ξ w).1.comp (continuous_const.add continuous_id)) ht
    intro r hr
    simpa only [F, NNReal.coe_add, show (S : ℝ) = s from rfl,
      Real.coe_toNNReal r hr.1] using
      shifted_flow_equation hQ hJ ξ w hs hr.1
  have hz (Q : EuclidCoords ι d → ℝ) (hQ : EuclidPotential Q γ)
      (J : EuclidFlow N) (hJ : J.IsSolution N Q) (C : PathFlow Q)
      (ξ : N.Ω) (w : EuclidCoords ι d) : J ξ w t = C.run (Z ξ) w t := by
    apply path_flow_agrees hQ C (Z ξ) w (J ξ w) (hJ.2 ξ w).1 ht
    intro r hr
    simpa [Z, Real.coe_toNNReal r hr.1] using (hJ.2 ξ w).2 r hr.1
  let Q (p : Path (EuclidCoords ι d)) := (A.run p z s, B.run p v s)
  have hmQ : Measurable Q :=
    (A.measurable_run.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).prodMk
      (B.measurable_run.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
  have hUF : IndepFun U F N.law := by
    have h := hind.comp hmQ measurable_id
    have he : Q ∘ P = U := by
      funext ξ
      exact Prod.ext (hp W hW X hX A ξ z).symm (hp V hV Y hY B ξ v).symm
    rwa [he, Function.id_comp] at h
  have hprod := hUF.map_prod_eq_prod_map_map hU.aemeasurable hmF.aemeasurable
  rw [heq, Measure.map_prod_map _ _ hU hmZ] at hprod
  let R (p : (EuclidCoords ι d × EuclidCoords ι d) × Path (EuclidCoords ι d)) :=
    (A.run p.2 p.1.1 t, B.run p.2 p.1.2 t)
  have hmR : Measurable R :=
    (A.measurable_run.comp (measurable_snd.prodMk
      (measurable_fst.fst.prodMk measurable_const))).prodMk
      (B.measurable_run.comp (measurable_snd.prodMk
        (measurable_fst.snd.prodMk measurable_const)))
  have h := congrArg (Measure.map R) hprod
  rw [Measure.map_map hmR (hU.prodMk hmF),
    Measure.map_map hmR (hU.prodMap hmZ)] at h
  change N.law.map (fun ξ => R (U ξ,F ξ)) =
    (N.law.prod N.law).map (fun p => R (U p.1,Z p.2)) at h
  simpa only [R,U, ← hf W hW X hX A, ← hf V hV Y hY B,
    ← hz W hW X hX A, ← hz V hV Y hY B] using h

end SigmaModel.EuclidPair
