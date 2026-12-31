module

public import SigmaModel.Proofs.Euclid.ParamFlow.Drift
public import SigmaModel.Proofs.Euclid.ParamFlow.PathSolution
public import SigmaModel.Proofs.Euclid.ParamFlow.SmoothPaths

/-! EuclidParamFlowExists, P2:L2625–2635. Smooth finite-time solutions of the
additive-noise integral equation, with a jointly measurable Picard choice. -/

public section

namespace SigmaModel

open Set Filter MeasureTheory Function EuclidParamFlowTools
open scoped Topology NNReal

noncomputable section

namespace EuclidParamFlowTools

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ} {γ : ℝ}

theorem family_grad_lipschitz (hW : EuclidFamily U W γ) {p : κ → ℝ} (hp : p ∈ U) :
    ∃ K : ℝ≥0, ∀ᶠ q in 𝓝 p, LipschitzWith K (fun z => -euclidGrad (W q) z) := by
  obtain ⟨r,K,hr,hrU,hK⟩ := hW.2.2 p hp
  let K' : ℝ≥0 := ⟨max 0 K, le_max_left _ _⟩
  refine ⟨Fintype.card (EuclidCoord ι d) * K',?_⟩
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  exact (grad_lipschitz (hW.2.1 q (hrU hq)).2.1.1
    (fun z c e => (hK q hq z c e).trans (le_max_right _ _))).neg

/-- The solution on a compact time interval is smooth in parameter as a map
into continuous functions. This also applies to any solution with the defining
integral equation. -/
theorem paramPath_smooth (hW : EuclidFamily U W γ)
    {p : κ → ℝ} (hp : p ∈ U) {T : ℝ} (hT : 0 ≤ T)
    (w : ℝ → EuclidCoords ι d) (hw : Continuous w)
    (X : (κ → ℝ) → ℝ → EuclidCoords ι d)
    (hX : ∀ q ∈ U, Continuous (X q) ∧ ∀ t, 0 ≤ t →
      X q t = w t - ∫ s in 0..t, euclidGrad (W q) (X q s)) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q => ContinuousMap.mkD (fun t : Icc 0 T => X q t) 0) p := by
  obtain ⟨K,hK⟩ := family_grad_lipschitz hW hp
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun q z => -euclidGrad (W q) z))
      (U ×ˢ univ) := (grad_smooth hW.1.1 hW.1.2.1).neg
  let w' : C(Icc 0 T,EuclidCoords ι d) := ⟨w ∘ Subtype.val,hw.comp continuous_subtype_val⟩
  apply contDiffAt_path_solution hW.1.1 hp hf hK hT w'
  filter_upwards [hW.1.1.mem_nhds hp] with q hq
  intro t
  have hc : Continuous (fun t : Icc 0 T => X q t) :=
    (hX q hq).1.comp continuous_subtype_val
  rw [ContinuousMap.mkD_of_continuous hc]
  change X q t = w t + ∫ s in 0..(t : ℝ), -euclidGrad (W q) (X q (projIcc 0 T hT s))
  rw [(hX q hq).2 t t.2.1, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le t.2.1]
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.2.2⟩
  simp only [projIcc_of_mem hT hsT]

private def extendedDrift (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ) :
    (κ → ℝ) → EuclidCoords ι d → EuclidCoords ι d :=
  by
    classical
    exact fun q z => if q ∈ U then -euclidGrad (W q) z else 0

omit [Fintype κ] [DecidableEq κ] in
private theorem extendedDrift_eq {p : κ → ℝ} (hq : p ∈ U) :
    extendedDrift U W p = fun z => -euclidGrad (W p) z := by
  funext z
  simp [extendedDrift,hq]

private theorem extendedDrift_measurable (hW : EuclidFamily U W γ) :
    Measurable (Function.uncurry (extendedDrift U W)) := by
  classical
  have ho : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hW.1.1.prod isOpen_univ
  have hc := (grad_smooth hW.1.1 hW.1.2.1).neg.continuousOn
  convert hc.measurable_piecewise (continuousOn_const (c := (0 : EuclidCoords ι d)))
    ho.measurableSet using 1
  funext p
  simp [extendedDrift,Function.uncurry,piecewise]

private theorem extendedDrift_lipschitz (hW : EuclidFamily U W γ) (q : κ → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (extendedDrift U W q) := by
  classical
  by_cases hq : q ∈ U
  · obtain ⟨K,hK⟩ := family_grad_lipschitz hW hq
    rw [extendedDrift_eq hq]
    exact ⟨K,hK.self_of_nhds⟩
  · refine ⟨0,?_⟩
    have h : extendedDrift U W q = fun _ => 0 := by funext z; simp [extendedDrift,hq]
    rw [h]
    exact LipschitzWith.const _

private def candidate (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (N : EuclidNoise ι d) : EuclidParamFlow κ N :=
  fun q ξ z => pathSolution (extendedDrift U W q) (fun s => z + N.path ξ s)

private theorem candidate_measurable (hW : EuclidFamily U W γ) (N : EuclidNoise ι d)
    [MeasurableSpace N.Ω] (hNm : Measurable (uncurry N.path))
    (hNc : ∀ ξ, Continuous (N.path ξ)) :
    Measurable (fun p : (κ → ℝ) × N.Ω × EuclidCoords ι d × ℝ =>
      candidate U W N p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  exact pathSolution_measurable_initial (f := extendedDrift U W) (w := N.path)
    (extendedDrift_measurable hW) hNm (extendedDrift_lipschitz hW) hNc

private theorem candidate_path (hW : EuclidFamily U W γ) (N : EuclidNoise ι d)
    (hNc : ∀ ξ, Continuous (N.path ξ)) (q : κ → ℝ) (hq : q ∈ U) (ξ : N.Ω)
    (z : EuclidCoords ι d) :
    Continuous (candidate U W N q ξ z) ∧ ∀ t, 0 ≤ t →
      candidate U W N q ξ z t = z + N.path ξ t -
        ∫ s in 0..t, euclidGrad (W q) (candidate U W N q ξ z s) := by
  obtain ⟨K,hK⟩ := extendedDrift_lipschitz hW q
  have hw : Continuous (fun s => z + N.path ξ s) := continuous_const.add (hNc ξ)
  refine ⟨pathSolution_continuous hK hw,?_⟩
  intro t ht
  have h := pathSolution_eq hK hw ht
  change candidate U W N q ξ z t = z + N.path ξ t +
    ∫ s in 0..t, extendedDrift U W q (candidate U W N q ξ z s) at h
  rw [extendedDrift_eq hq, intervalIntegral.integral_neg, ← sub_eq_add_neg] at h
  exact h

private theorem candidate_smooth (hW : EuclidFamily U W γ) (N : EuclidNoise ι d)
    (hNc : ∀ ξ, Continuous (N.path ξ)) (ξ : N.Ω) (z : EuclidCoords ι d)
    (t : ℝ) (ht : 0 ≤ t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => candidate U W N q ξ z t) U := by
  apply hW.1.1.contDiffOn_iff.mpr
  intro q hq
  have h := paramPath_smooth hW hq ht (fun s => z + N.path ξ s)
    (continuous_const.add (hNc ξ)) (fun p => candidate U W N p ξ z)
      (fun p hp => candidate_path hW N hNc p hp ξ z)
  have he := (ContinuousMap.evalCLM ℝ (⟨t,ht,le_rfl⟩ : Icc 0 t)).contDiff.contDiffAt.comp q h
  apply he.congr_of_eventuallyEq
  filter_upwards [hW.1.1.mem_nhds hq] with p hp
  change candidate U W N p ξ z t =
    ContinuousMap.mkD (fun s : Icc 0 t => candidate U W N p ξ z s) 0 ⟨t,ht,le_rfl⟩
  have hc : Continuous (fun s : Icc 0 t => candidate U W N p ξ z s) :=
    (candidate_path hW N hNc p hp ξ z).1.comp continuous_subtype_val
  rw [ContinuousMap.mkD_of_continuous hc]
  rfl

private theorem measurable_slice {A B V : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] {f : A → B → V} (hf : Measurable (uncurry f)) (a : A) :
    Measurable (f a) :=
  hf.comp (measurable_const.prodMk measurable_id)

private theorem candidate_solution (hW : EuclidFamily U W γ) (N : EuclidNoise ι d)
    (hNc : ∀ ξ, Continuous (N.path ξ))
    (hNm : letI := N.space; Measurable (uncurry N.path)) :
    (candidate U W N).IsSolution N U W := by
  let _ := N.space
  have hm := candidate_measurable hW N hNm hNc
  refine ⟨hm,?_,candidate_smooth hW N hNc⟩
  intro q hq
  unfold EuclidFlow.IsSolution
  refine ⟨?_,candidate_path hW N hNc q hq⟩
  exact measurable_slice (f := fun q (p : N.Ω × EuclidCoords ι d × ℝ) =>
    candidate U W N q p.1 p.2.1 p.2.2) hm q

end EuclidParamFlowTools

theorem EuclidParamFlowExists.proof : EuclidParamFlowExists.Stmt := by
  intro ι κ _ _ _ _ d γ b U W N _ hN hW
  let _ := N.space
  unfold EuclidNoise.IsBrownian at hN
  obtain ⟨_,hNm,hNc',_⟩ := hN
  have hNc : ∀ ξ, Continuous (N.path ξ) := fun ξ => (hNc' ξ).1
  exact ⟨candidate U W N, candidate_solution hW N hNc hNm⟩

end

end SigmaModel