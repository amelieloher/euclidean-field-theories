module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

public section

open MeasureTheory
open scoped ContDiff

namespace YMFlow.M1.Pointwise

section Param

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsFiniteMeasure P]

end Param

/-- A series of `C^n` functions with summable bounds on the derivatives on an open connected set
is `C^n` there, and the iterated derivatives are the sums of those of the terms. -/
theorem ser_contDiff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Set E)
    (hs : IsOpen s) (hc : IsPreconnected s) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : ι → E → F)
      (v : ℕ → ι → ℝ), (∀ i, ContDiff ℝ n (f i)) → (∀ k ≤ n, Summable (v k)) →
      (∀ k ≤ n, ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) →
      ContDiffOn ℝ n (fun x => ∑' i, f i x) s ∧
        ∀ x ∈ s, ∀ k ≤ n, iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x =
          ∑' i, iteratedFDeriv ℝ k (f i) x := by
  induction n with
  | zero =>
    intro F _ _ _ f v hf hv hb
    have hb0 : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ v 0 i := fun i x hx => by
      simpa using hb 0 le_rfl i x hx
    refine ⟨contDiffOn_zero.2 (continuousOn_tsum (fun i => (hf i).continuous.continuousOn)
      (hv 0 le_rfl) hb0), fun x hx k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
      (f := fun i => f i x))
  | succ n ih =>
    intro F _ _ _ f v hf hv hb
    have hd : ∀ i, Differentiable ℝ (f i) := fun i => (hf i).differentiable (by simp)
    have hb0 : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ v 0 i := fun i x hx => by
      simpa using hb 0 (by omega) i x hx
    have hb1 : ∀ i, ∀ x ∈ s, ‖fderiv ℝ (f i) x‖ ≤ v 1 i := fun i x hx => by
      simpa using hb 1 (by omega) i x hx
    have hf' : ∀ i, ContDiff ℝ n (fderiv ℝ (f i)) := fun i =>
      (hf i).fderiv_right (by push_cast; rfl)
    obtain ⟨hcd, hit⟩ := ih (E →L[ℝ] F) (fun i => fderiv ℝ (f i)) (fun k => v (k + 1)) hf'
      (fun k hk => hv (k + 1) (by omega)) (fun k hk i x hx => by
        rw [norm_iteratedFDeriv_fderiv]; exact hb (k + 1) (by omega) i x hx)
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hfd : ∀ x ∈ s, HasFDerivAt (fun y => ∑' i, f i y) (∑' i, fderiv ℝ (f i) x) x :=
      fun x hx => hasFDerivAt_tsum_of_isPreconnected (hv 1 (by omega)) hs hc
        (fun i y _ => (hd i y).hasFDerivAt) (fun i y hy => hb1 i y hy) hx₀
        (Summable.of_norm_bounded (hv 0 (by omega)) fun i => hb0 i x₀ hx₀) hx
    have hfd' : ∀ x ∈ s, fderiv ℝ (fun y => ∑' i, f i y) x = ∑' i, fderiv ℝ (f i) x :=
      fun x hx => (hfd x hx).fderiv
    refine ⟨?_, fun x hx k hk => ?_⟩
    · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hcd.congr fun x hx => hfd' x hx
    · rcases k with _ | k
      · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
        exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
          (f := fun i => f i x))
      · have hev : fderiv ℝ (fun y => ∑' i, f i y) =ᶠ[nhds x] fun y => ∑' i, fderiv ℝ (f i) y := by
          filter_upwards [hs.mem_nhds hx] with y hy using hfd' y hy
        have e1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k)
          (f := fun y => ∑' i, f i y) (x := x)
        simp only [Function.comp_apply] at e1
        rw [e1, (hev.iteratedFDeriv ℝ k).self_of_nhds, hit x hx k (by omega)]
        have e2 : ∀ i, iteratedFDeriv ℝ (k + 1) (f i) x =
            (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
              (iteratedFDeriv ℝ k (fun y => fderiv ℝ (f i) y) x) := by
          intro i
          rw [iteratedFDeriv_succ_eq_comp_right]; rfl
        simp_rw [e2]
        exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.toContinuousLinearEquiv.map_tsum
          (f := fun i => iteratedFDeriv ℝ k (fun y => fderiv ℝ (f i) y) x))

/-- The composition of the integral of multilinear maps with a linear map, bounded by an integral. -/
theorem norm_integral_compCLM_le {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsFiniteMeasure P] {j : ℕ} (T : E' →L[ℝ] E)
    (v : Z → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) (hmeas : AEStronglyMeasurable v P)
    {B : ℝ} (hB : ∀ x, ‖v x‖ ≤ B) {g : Z → ℝ} (hg : Integrable g P)
    (hvg : ∀ x, ‖(v x).compContinuousLinearMap (fun _ => T)‖ ≤ g x) :
    ‖(∫ x, v x ∂P).compContinuousLinearMap (fun _ => T)‖ ≤ ∫ x, g x ∂P := by
  have hint : Integrable v P := Integrable.of_bound hmeas B (Filter.Eventually.of_forall hB)
  have := ContinuousLinearMap.integral_comp_comm
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => T) :
      ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j => E') ℝ) hint
  have e : (∫ x, v x ∂P).compContinuousLinearMap (fun _ => T) =
      ∫ x, (v x).compContinuousLinearMap (fun _ => T) ∂P := this.symm
  rw [e]
  exact norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hvg)

/-- Evaluating an integral of multilinear maps. -/
theorem integral_cmm_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : Type*}
    [MeasurableSpace Z] (P : Measure Z) [IsFiniteMeasure P] {j : ℕ}
    (v : Z → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) (hmeas : AEStronglyMeasurable v P)
    {B : ℝ} (hB : ∀ x, ‖v x‖ ≤ B) (m : Fin j → E) :
    (∫ x, v x ∂P) m = ∫ x, v x m ∂P := by
  have hint : Integrable v P := Integrable.of_bound hmeas B (Filter.Eventually.of_forall hB)
  exact (ContinuousLinearMap.integral_comp_comm
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ m) hint).symm

end YMFlow.M1.Pointwise
