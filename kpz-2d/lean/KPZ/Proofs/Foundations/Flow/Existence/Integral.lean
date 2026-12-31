module

public import KPZ.Proofs.Foundations.Flow.Existence.Jets
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spatial derivatives of a time primitive

An integrable bound at each derivative order gives smooth spatial sections
and continuity of their derivatives jointly in the endpoint and space.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.Foundations.FlowExistence

private theorem continuous_integral_cutoff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → Plane → E}
    (hm : ∀ x, AEStronglyMeasurable (fun q => f q x) μ)
    (hc : ∀ q, Continuous (f q)) {B : ℝ → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ q ∂μ, ∀ x, ‖f q x‖ ≤ B q) :
    Continuous (fun p : ℝ × Plane => ∫ q in Iic p.1, f q p.2 ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro p
  simp only [ContinuousAt, ← integral_indicator measurableSet_Iic]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
  · exact Eventually.of_forall fun z => (hm z.2).indicator measurableSet_Iic
  · exact Eventually.of_forall fun z => hb.mono fun q hq => by
      by_cases hz : q ∈ Iic z.1
      · simpa only [indicator_of_mem hz] using hq z.2
      · rw [indicator_of_notMem hz, norm_zero]
        exact (norm_nonneg (f q z.2)).trans (hq z.2)
  · have hne : ∀ᵐ q ∂μ, q ≠ p.1 := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := μ) p.1
    filter_upwards [hne] with q hq
    have ht : Tendsto (Prod.fst : ℝ × Plane → ℝ) (𝓝 p) (𝓝 p.1) :=
      continuous_fst.continuousAt
    rcases lt_or_gt_of_ne hq with h | h
    · have hp : ∀ᶠ z : ℝ × Plane in 𝓝 p, q < z.1 :=
        ht (Ioi_mem_nhds h)
      rw [indicator_of_mem (show q ∈ Iic p.1 from h.le)]
      exact ((hc q).comp continuous_snd).continuousAt.tendsto.congr'
        (hp.mono fun z hz => (indicator_of_mem (show q ∈ Iic z.1 from hz.le) _).symm)
    · have hp : ∀ᶠ z : ℝ × Plane in 𝓝 p, z.1 < q :=
        ht (Iio_mem_nhds h)
      rw [indicator_of_notMem (show q ∉ Iic p.1 from h.not_ge)]
      exact tendsto_const_nhds.congr' (hp.mono fun z hz => (indicator_of_notMem (show q ∉ Iic z.1 from hz.not_ge) _).symm)

public theorem jet_integral_cutoff {μ : Measure ℝ} [NullSingletonClass μ] {u : ℝ → Plane → ℝ}
    (hs : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (u q))
    (hm : ∀ j x, AEStronglyMeasurable (fun q => iteratedFDeriv ℝ j (u q) x) μ)
    (hB : ∀ j, ∃ B : ℝ → ℝ, Integrable B μ ∧ ∀ᵐ q ∂μ,
      ∀ x, ‖iteratedFDeriv ℝ j (u q) x‖ ≤ B q) :
    let F (t : ℝ) (x : Plane) := ∫ q in Iic t, u q x ∂μ
    (∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t)) ∧
    ∀ j, Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (F p.1) p.2) := by
  intro F
  choose B hBi hB using hB
  have hInt (j : ℕ) (x : Plane) {ν : Measure ℝ} (hν : ν ≤ μ) :
      Integrable (fun q => iteratedFDeriv ℝ j (u q) x) ν :=
    ((hBi j).mono' (hm j x) ((hB j).mono fun q hq => hq x)).mono_measure hν
  have hd (t : ℝ) (j : ℕ) (x : Plane) :
      HasFDerivAt (fun y => ∫ q in Iic t, iteratedFDeriv ℝ j (u q) y ∂μ)
        (∫ q in Iic t, fderiv ℝ (iteratedFDeriv ℝ j (u q)) x ∂μ) x := by
    let ν := μ.restrict (Iic t)
    have hν : ν ≤ μ := Measure.restrict_le_self
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Plane) ℝ
    have he (q : ℝ) (y : Plane) :
        fderiv ℝ (iteratedFDeriv ℝ j (u q)) y = C (iteratedFDeriv ℝ (j + 1) (u q) y) := rfl
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := ν) (𝕜 := ℝ) (s := univ)
      (F' := fun y q => fderiv ℝ (iteratedFDeriv ℝ j (u q)) y)
      (bound := B (j + 1)) univ_mem
      (Eventually.of_forall fun y => (hm j y).mono_measure hν) (hInt j x hν) ?_ ?_
      ((hBi (j + 1)).mono_measure hν) ?_
    · simp_rw [he]
      exact (C.continuous.comp_aestronglyMeasurable (hm (j + 1) x)).mono_measure hν
    · exact ae_mono hν ((hB (j + 1)).mono fun q hq y _ => by simpa only [he, C.norm_map] using hq y)
    · exact Eventually.of_forall fun q y _ => ((hs q).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top j) y).hasFDerivAt
  have hj (t : ℝ) (j : ℕ) (x : Plane) :
      iteratedFDeriv ℝ j (F t) x = ∫ q in Iic t, iteratedFDeriv ℝ j (u q) x ∂μ := by
    let ν := μ.restrict (Iic t)
    have hν : ν ≤ μ := Measure.restrict_le_self
    induction j generalizing x with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        show F t x = ∫ q, u q x ∂ν from rfl]
      have hi : Integrable (fun q => u q x) ν := by
        apply ((hBi 0).mono' ?_ ((hB 0).mono fun q hq => ?_)).mono_measure hν
        · exact (((continuousMultilinearCurryFin0 ℝ Plane ℝ).continuous.comp_aestronglyMeasurable
            (hm 0 x))).congr (Eventually.of_forall fun q => by
              change (continuousMultilinearCurryFin0 ℝ Plane ℝ) (iteratedFDeriv ℝ 0 (u q) x) = _
              rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply])
        · simpa only [norm_iteratedFDeriv_zero] using hq x
      let L : ℝ →L[ℝ] Jet 0 :=
        (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      exact (L.integral_comp_comm hi).symm
    | succ j ih =>
      let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Plane) ℝ
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        show iteratedFDeriv ℝ j (F t) = fun y => ∫ q, iteratedFDeriv ℝ j (u q) y ∂ν
          from funext ih, (hd t j x).fderiv]
      change C.symm (∫ q, C (iteratedFDeriv ℝ (j + 1) (u q) x) ∂ν) = _
      let L : Jet (j + 1) →L[ℝ] (Plane →L[ℝ] Jet j) :=
        C.toContinuousLinearEquiv.toContinuousLinearMap
      have hcomm : (∫ q, C (iteratedFDeriv ℝ (j + 1) (u q) x) ∂ν) =
          C (∫ q, iteratedFDeriv ℝ (j + 1) (u q) x ∂ν) := by
        change (∫ q, L (iteratedFDeriv ℝ (j + 1) (u q) x) ∂ν) =
          L (∫ q, iteratedFDeriv ℝ (j + 1) (u q) x ∂ν)
        exact ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := Jet (j + 1))
          (Fₗ := Plane →L[ℝ] Jet j) L (hInt (j + 1) x hν)
      rw [hcomm, C.symm_apply_apply]
  have hc (j : ℕ) : Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (F p.1) p.2) := by
    simp_rw [hj]
    exact continuous_integral_cutoff (hm j)
      (fun q => (hs q).continuous_iteratedFDeriv (by simp)) (hBi j) (hB j)
  refine ⟨fun t => ?_, hc⟩
  apply contDiff_iff_continuous_differentiable.2
  refine ⟨fun j _ => (hc j).comp (continuous_const.prodMk continuous_id), fun j _ => ?_⟩
  intro x
  rw [funext (hj t j)]
  exact (hd t j x).differentiableAt

end KPZ.Foundations.FlowExistence
