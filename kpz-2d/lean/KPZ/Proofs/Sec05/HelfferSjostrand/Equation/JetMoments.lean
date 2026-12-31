module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Jets
public import KPZ.Statements.Foundations.HeightDerivative

/-!
# Moments of spatial derivatives from a smooth initial height

The uniform moments and the initial trace of the derivatives of the heights
supply the bounds needed for the tangent drift in (2.4).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations Foundations.FlowExistence

private theorem enorm_continuousMap_le {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] (g : C(K, E)) {A : ℝ≥0∞} (h : ∀ x, ‖g x‖ₑ ≤ A) : ‖g‖ₑ ≤ A := by
  by_cases ha : A = ⊤
  · rw [ha]
    exact le_top
  rw [← ENNReal.ofReal_toReal ha, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (ContinuousMap.norm_le g ENNReal.toReal_nonneg).mpr
  intro x
  have H := ENNReal.toReal_mono ha (h x)
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using H

private theorem component_enorm_le {l : ℝ≥0∞} {u : Height}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 3) :
    ‖jetsOn l u j‖ₑ ≤ ⨆ x, ‖iteratedFDeriv ℝ j.1 u x‖ₑ := by
  apply enorm_continuousMap_le
  intro x
  rw [jetsOn_apply hu]
  exact le_iSup (fun x => ‖iteratedFDeriv ℝ j.1 u x‖ₑ) x.1

private theorem component_sub_enorm_le {l : ℝ≥0∞} {u w : Height}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (j : Fin 3) :
    ‖jetsOn l u j - jetsOn l w j‖ₑ ≤
      ⨆ x, ‖iteratedFDeriv ℝ j.1 (fun x => u x - w x) x‖ₑ := by
  apply enorm_continuousMap_le
  intro x
  rw [ContinuousMap.sub_apply, jetsOn_apply hu, jetsOn_apply hw]
  have h := le_iSup (fun x => ‖iteratedFDeriv ℝ j.1 (fun x => u x - w x) x‖ₑ) x.1
  have he : (fun x => u x - w x) = (u : Plane → ℝ) - (w : Plane → ℝ) := rfl
  rw [he, iteratedFDeriv_sub (hu.of_le (by simp)) (hw.of_le (by simp))] at h
  simpa only [he, iteratedFDeriv_sub (hu.of_le (by simp)) (hw.of_le (by simp)),
    Pi.sub_apply] using h

/-- On a finite nonempty product with the supremum norm, `‖g‖ ^ p ≤ ∑ i, ‖g i‖ ^ p`. -/
public theorem enorm_pi_pow_le_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] (g : (i : ι) → E i) (p : ℕ) :
    ‖g‖ₑ ^ p ≤ ∑ i, ‖g i‖ₑ ^ p := by
  classical
  obtain ⟨i, _, hi⟩ :=
    (Finset.univ : Finset ι).exists_mem_eq_sup Finset.univ_nonempty (fun i => ‖g i‖₊)
  have he : ‖g‖ₑ = ‖g i‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Pi.norm_def, hi]
    rfl
  rw [he]
  exact Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ ‖g j‖ₑ ^ p)) (Finset.mem_univ i)

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {h : Height}

/-- The spatial derivatives restricted to the compact ball have moments bounded uniformly down to
time zero. -/
public theorem jets_moment (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hh : IsPeriodic l h) (hs : ContDiff ℝ (⊤ : ℕ∞) h) {H : ℝ × Ω → Height}
    (hH : Measurable H) (hHs : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (H p))
    (hHeq : ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, H (t, ω) = flow η d v ξ 0 t h ω)
    (T : ℝ) (p : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∫⁻ ω, ‖jetsOn l (H (t, ω))‖ₑ ^ p ∂P ≤ C := by
  classical
  have hb (j : Fin 3) := ((hstart η d v l hd hv hdl hlt Ω P ξ hξ h hh p).1 hs j.1).1 T
  choose B hB using hb
  refine ⟨∑ j, ENNReal.ofReal (B j), ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top),
    fun t ht => ?_⟩
  let F (j : Fin 3) (ω : Ω) := ‖jetsOn l (H (t, ω)) j‖ₑ ^ p
  have hm (j : Fin 3) : Measurable (F j) := by
    have Hm := (measurable_jetsOn l).comp
      (hH.comp (measurable_const (a := t) |>.prodMk measurable_id))
    exact ((continuous_enorm.measurable.comp ((measurable_pi_apply j).comp Hm))).pow_const _
  calc
    (∫⁻ ω, ‖jetsOn l (H (t, ω))‖ₑ ^ p ∂P) ≤ ∫⁻ ω, ∑ j, F j ω ∂P :=
      lintegral_mono fun ω => enorm_pi_pow_le_sum _ _
    _ = ∑ j, ∫⁻ ω, F j ω ∂P := lintegral_finsetSum _ fun j _ => hm j
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      refine (lintegral_mono_ae ?_).trans (hB j t ht)
      filter_upwards [hHeq t ht.1] with ω he
      exact pow_le_pow_left' ((component_enorm_le (hHs (t, ω)) j).trans_eq (by rw [he])) _

/-- For a smooth initial height, the spatial derivatives on the compact ball converge in every
finite moment to their initial values. -/
public theorem jets_square_start (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hh : IsPeriodic l h) (hs : ContDiff ℝ (⊤ : ℕ∞) h) {H : ℝ × Ω → Height}
    (hH : Measurable H) (hHs : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (H p))
    (hHeq : ∀ t, 0 < t → ∀ᵐ ω ∂P, H (t, ω) = flow η d v ξ 0 t h ω) :
    Tendsto (fun t => ∫⁻ ω, ‖jetsOn l (H (t, ω)) - jetsOn l h‖ₑ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let F (j : Fin 3) (t : ℝ) (ω : Ω) := ‖jetsOn l (H (t, ω)) j - jetsOn l h j‖ₑ ^ 2
  have hm (j : Fin 3) (t : ℝ) : Measurable (F j t) := by
    have Hm : Measurable (fun ω => jetsOn l (H (t, ω)) j) :=
      (measurable_pi_apply j).comp ((measurable_jetsOn l).comp
        (hH.comp ((measurable_const (a := t)).prodMk measurable_id)))
    exact (continuous_enorm.measurable.comp (Hm.sub_const (jetsOn l h j))).pow_const _
  have hj (j : Fin 3) : Tendsto (fun t => ∫⁻ ω, F j t ω ∂P) (𝓝[>] 0) (𝓝 0) := by
    have hb := ((hstart η d v l hd hv hdl hlt Ω P ξ hξ h hh 2).1 hs j.1).2 (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply lintegral_mono_ae
    filter_upwards [hHeq t ht] with ω he
    exact pow_le_pow_left' ((component_sub_enorm_le (hHs (t, ω)) hs j).trans_eq (by rw [he])) _
  have hsum : Tendsto (fun t => ∑ j, ∫⁻ ω, F j t ω ∂P) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ => hj j
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro t
  change _ ≤ ∑ j, ∫⁻ ω, F j t ω ∂P
  rw [← lintegral_finsetSum _ (fun j _ => hm j t)]
  exact lintegral_mono fun ω => enorm_pi_pow_le_sum _ _

end KPZ.HelfferSjostrand.Equation
