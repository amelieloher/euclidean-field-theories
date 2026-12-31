module

public import SigmaModel.Proofs.Euclid.ParamFlow.Exists
public import SigmaModel.Proofs.Euclid.ParamFlow.Partial

/-! Differentiation of the path equation as an identity in a Banach space
of continuous paths. The initial point and noise are kept fixed, P2:L2627–2635. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter Function MeasureTheory
open scoped Topology

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ} {γ : ℝ}
  {T : ℝ}

theorem continuous_force (hW : EuclidFamily U W γ)
    {q : κ → ℝ} (hq : q ∈ U) {X : ℝ → EuclidCoords ι d} (hX : Continuous X) :
    Continuous (fun s => euclidGrad (W q) (X s)) := by
  have h : ContinuousOn (fun s => euclidGrad (W q) (X s)) univ :=
    (grad_smooth hW.1.1 hW.1.2.1).continuousOn.comp
    (continuous_const.prodMk hX).continuousOn
    (fun s _ => show (q,X s) ∈ U ×ˢ univ from ⟨hq,mem_univ _⟩)
  exact continuousOn_univ.mp h

omit [DecidableEq ι] in
theorem pathPartial_eval (hU : IsOpen U) {p : κ → ℝ} (hp : p ∈ U)
    {X : (κ → ℝ) → ℝ → EuclidCoords ι d}
    (hX : ∀ q ∈ U, Continuous (X q))
    (hS : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => ContinuousMap.mkD (fun t : Icc 0 T => X q t) 0) U)
    (J : List κ) (t : Icc 0 T) :
    pathPartial (fun q => ContinuousMap.mkD (fun s : Icc 0 T => X q s) 0) J p t =
      pathPartial (fun q => X q t) J p := by
  let A : C(Icc 0 T,EuclidCoords ι d) →L[ℝ] EuclidCoords ι d := ContinuousMap.evalCLM ℝ t
  have h := pathPartial_clm hU hS A J hp
  refine h.symm.trans ?_
  apply (pathPartial_congr (p := p) ?_ J).self_of_nhds
  filter_upwards [hU.mem_nhds hp] with q hq
  have hc : Continuous (fun s : Icc 0 T => X q s) :=
    (hX q hq).comp continuous_subtype_val
  change ContinuousMap.mkD (fun s : Icc 0 T => X q s) 0 t = X q t
  rw [ContinuousMap.mkD_of_continuous hc]
  rfl

theorem forcePath_smooth (hW : EuclidFamily U W γ)
    {X : (κ → ℝ) → ℝ → EuclidCoords ι d}
    (hX : ∀ q ∈ U, Continuous (X q))
    (hS : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => ContinuousMap.mkD (fun t : Icc 0 T => X q t) 0) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ContinuousMap.mkD
      (fun t : Icc 0 T => euclidGrad (W q) (X q t)) 0) U := by
  apply hW.1.1.contDiffOn_iff.mpr
  intro p hp
  obtain ⟨g,hg,hgf⟩ := exists_smooth_chart_extension
    (f := fun q z => euclidGrad (W q) z) hW.1.1 hp (grad_smooth hW.1.1 hW.1.2.1)
  have hc := (hS.contDiffAt (hW.1.1.mem_nhds hp))
  let f : C((κ → ℝ) × EuclidCoords ι d,EuclidCoords ι d) := ⟨uncurry g,hg.continuous⟩
  have hcomp := contDiff_pathComp (T := Icc 0 T) f hg
  have hpair := (pairPath (P := κ → ℝ) (E := EuclidCoords ι d) (T := T)).contDiff
    |>.contDiffAt.comp p (contDiffAt_id.prodMk hc)
  apply (hcomp.contDiffAt.comp p hpair).congr_of_eventuallyEq
  filter_upwards [hW.1.1.mem_nhds hp,hgf] with q hq hgq
  have hct : Continuous (fun t : Icc 0 T => euclidGrad (W q) (X q t)) :=
    (continuous_force hW hq (hX q hq)).comp continuous_subtype_val
  have hc' : Continuous (fun t : Icc 0 T => X q t) :=
    (hX q hq).comp continuous_subtype_val
  apply ContinuousMap.ext
  intro t
  change ContinuousMap.mkD _ 0 t = f.comp (pairPath (q,ContinuousMap.mkD _ 0)) t
  rw [ContinuousMap.mkD_of_continuous hct,ContinuousMap.mkD_of_continuous hc']
  simp only [ContinuousMap.comp_apply,pairPath_apply]
  exact (hgq _).symm

/-- Differentiate the path integral equation at fixed additive forcing. -/
theorem differentiated_path (hW : EuclidFamily U W γ) {p : κ → ℝ} (hp : p ∈ U)
    (hT : 0 ≤ T) (w : ℝ → EuclidCoords ι d) (hw : Continuous w)
    (X : (κ → ℝ) → ℝ → EuclidCoords ι d)
    (hX : ∀ q ∈ U, Continuous (X q) ∧ ∀ t, 0 ≤ t →
      X q t = w t - ∫ s in 0..t, euclidGrad (W q) (X q s))
    (J : List κ) (hJ : J ≠ []) :
    ∃ u v : C(Icc 0 T,EuclidCoords ι d),
      (∀ t : Icc 0 T, u t = pathPartial (fun q => X q t) J p ∧
        v t = pathPartial (fun q => euclidGrad (W q) (X q t)) J p) ∧
      u = -pathIntegral hT v := by
  let S := fun q => ContinuousMap.mkD (fun t : Icc 0 T => X q t) 0
  let F := fun q => ContinuousMap.mkD (fun t : Icc 0 T => euclidGrad (W q) (X q t)) 0
  let A : C(Icc 0 T,EuclidCoords ι d) := ⟨w ∘ Subtype.val,hw.comp continuous_subtype_val⟩
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) S U := hW.1.1.contDiffOn_iff.mpr (fun _ hq =>
    paramPath_smooth hW hq hT w hw X hX)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F U := forcePath_smooth hW (fun q hq => (hX q hq).1) hS
  refine ⟨pathPartial S J p,pathPartial F J p,?_,?_⟩
  · intro t
    exact ⟨pathPartial_eval hW.1.1 hp (fun q hq => (hX q hq).1) hS J t,
      pathPartial_eval hW.1.1 hp (fun q hq => continuous_force hW hq (hX q hq).1) hF J t⟩
  · have he : S =ᶠ[𝓝 p] (fun q => A - pathIntegral hT (F q)) := by
      filter_upwards [hW.1.1.mem_nhds hp] with q hq
      have hc : Continuous (fun t : Icc 0 T => X q t) :=
        (hX q hq).1.comp continuous_subtype_val
      have hc' : Continuous (fun t : Icc 0 T => euclidGrad (W q) (X q t)) :=
        (continuous_force hW hq (hX q hq).1).comp continuous_subtype_val
      apply ContinuousMap.ext
      intro t
      change ContinuousMap.mkD _ 0 t = w t - pathIntegral hT (F q) t
      rw [ContinuousMap.mkD_of_continuous hc]
      change X q t = _
      rw [(hX q hq).2 t t.2.1]
      congr 1
      symm
      apply pathIntegral_of_extension
      intro s
      change ContinuousMap.mkD _ 0 s = _
      rw [ContinuousMap.mkD_of_continuous hc']
      rfl
    rw [(pathPartial_congr he J).self_of_nhds]
    change pathPartial (fun q => A - ((pathIntegral hT) ∘ F) q) J p = _
    rw [pathPartial_sub hW.1.1 contDiffOn_const
        ((pathIntegral hT).contDiff.comp_contDiffOn hF) J hp,
      pathPartial_const A J hJ,Pi.zero_apply,zero_sub]
    exact congrArg Neg.neg (pathPartial_clm hW.1.1 hF (pathIntegral hT) J hp)

end

end SigmaModel.EuclidParamFlowTools
