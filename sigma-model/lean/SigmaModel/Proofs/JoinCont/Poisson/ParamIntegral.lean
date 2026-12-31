module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Differentiation of parametric integrals whose integrand vanishes off a fixed compact set.
General lemmas, used for `JoinContPoissonTest` (C3, P2:L4094–4127).
-/

public section

open MeasureTheory Set Function Metric
open scoped Topology

namespace SigmaModel.CompactParamIntegral

universe u v

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  {s : Set P} {k : Set G}

omit [NormedSpace ℝ P] [NormedSpace ℝ G] in
/-- A slice of a jointly continuous integrand with support in a compact set is integrable. -/
theorem integrable_slice {E : Type*} [NormedAddCommGroup E] {F : P → G → E}
    (hk : IsCompact k) (h0 : ∀ p ∈ s, ∀ y ∉ k, F p y = 0)
    (hF : ContinuousOn (uncurry F) (s ×ˢ univ)) {p : P} (hp : p ∈ s) :
    Integrable (F p) μ := by
  have hc : Continuous (F p) :=
    hF.comp_continuous (Continuous.prodMk_right p) fun y => ⟨hp, mem_univ y⟩
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hk (h0 p hp))

omit [MeasurableSpace G] [BorelSpace G] in
/-- The partial derivative in the parameter, written with the joint derivative. -/
private theorem fderiv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : P → G → E} (hs : IsOpen s) (hF : ContDiffOn ℝ 1 (uncurry F) (s ×ˢ univ))
    {p : P} (hp : p ∈ s) (y : G) :
    HasFDerivAt (fun q => F q y)
      ((fderiv ℝ (uncurry F) (p, y)).comp (ContinuousLinearMap.inl ℝ P G)) p := by
  have hd : DifferentiableAt ℝ (uncurry F) (p, y) :=
    (hF.contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hp, mem_univ y⟩)).differentiableAt
      one_ne_zero
  exact hd.hasFDerivAt.comp (f := fun q : P => (q, y)) p (hasFDerivAt_prodMk_left p y)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem contDiffOn_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : P → G → E} (hs : IsOpen s) {n m : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n (uncurry F) (s ×ˢ univ)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m
      (uncurry fun p y => (fderiv ℝ (uncurry F) (p, y)).comp (ContinuousLinearMap.inl ℝ P G))
      (s ×ˢ univ) :=
  (hF.fderiv_of_isOpen (hs.prod isOpen_univ) hmn).clm_comp contDiffOn_const

/-- Differentiation under the integral sign. -/
theorem hasFDerivAt_integral [ProperSpace P] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : P → G → E} (hs : IsOpen s) (hk : IsCompact k)
    (h0 : ∀ p ∈ s, ∀ y ∉ k, F p y = 0) (hF : ContDiffOn ℝ 1 (uncurry F) (s ×ˢ univ))
    {p₀ : P} (hp₀ : p₀ ∈ s) :
    HasFDerivAt (fun p => ∫ y, F p y ∂μ) (∫ y, fderiv ℝ (fun p => F p y) p₀ ∂μ) p₀ ∧
      Integrable (fun y => fderiv ℝ (fun p => F p y) p₀) μ := by
  set D : P → G → P →L[ℝ] E := fun p y =>
    (fderiv ℝ (uncurry F) (p, y)).comp (ContinuousLinearMap.inl ℝ P G) with hD
  have hDc : ContinuousOn (uncurry D) (s ×ˢ univ) :=
    (contDiffOn_partial (m := 0) hs hF (by simp)).continuousOn
  have hDe : ∀ p ∈ s, ∀ y, fderiv ℝ (fun q => F q y) p = D p y :=
    fun p hp y => (fderiv_slice hs hF hp y).fderiv
  have hD0 : ∀ p ∈ s, ∀ y ∉ k, D p y = 0 := by
    intro p hp y hy
    rw [← hDe p hp]
    have he : (fun q => F q y) =ᶠ[𝓝 p] fun _ => (0 : E) := by
      filter_upwards [hs.mem_nhds hp] with q hq using h0 q hq y hy
    rw [he.fderiv_eq]
    simp
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hs.mem_nhds hp₀)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ r).prod hk).exists_bound_of_continuousOn
    (hDc.mono (prod_mono hrs (subset_univ _)))
  have hbs : ball p₀ r ⊆ s := ball_subset_closedBall.trans hrs
  have hFi : ∀ p ∈ s, Integrable (F p) μ := fun p hp =>
    integrable_slice hk h0 hF.continuousOn hp
  have hDi : Integrable (D p₀) μ := integrable_slice hk hD0 hDc hp₀
  have hmain : HasFDerivAt (fun p => ∫ y, F p y ∂μ) (∫ y, D p₀ y ∂μ) p₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D)
      (bound := k.indicator fun _ => C) (ball_mem_nhds _ hr) ?_ (hFi p₀ hp₀)
      hDi.aestronglyMeasurable (ae_of_all _ fun y p hp => ?_) ?_
      (ae_of_all _ fun y p hp => fderiv_slice hs hF (hbs hp) y)
    · filter_upwards [hs.mem_nhds hp₀] with p hp using (hFi p hp).aestronglyMeasurable
    · by_cases hy : y ∈ k
      · rw [indicator_of_mem hy]
        exact hC (p, y) ⟨ball_subset_closedBall hp, hy⟩
      · rw [indicator_of_notMem hy, hD0 p (hbs hp) y hy, norm_zero]
    · exact (integrable_indicator_iff hk.measurableSet).2
        (integrableOn_const hk.measure_lt_top.ne)
  have he : (fun y => fderiv ℝ (fun p => F p y) p₀) = D p₀ := funext fun y => hDe p₀ hp₀ y
  rw [he]
  exact ⟨hmain, hDi⟩

/-- Smoothness of a parametric integral with compactly supported integrand. -/
theorem contDiffOn_integral [ProperSpace P] (hs : IsOpen s) (hk : IsCompact k) (n : ℕ)
    {E : Type (max u v)} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P → G → E}
    (h0 : ∀ p ∈ s, ∀ y ∉ k, F p y = 0) (hF : ContDiffOn ℝ n (uncurry F) (s ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ y, F p y ∂μ) s := by
  induction n generalizing E F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    exact continuousOn_integral_of_compact_support hk hF fun p y hp hy => h0 p hp y hy
  | succ n ih =>
    have h1 : ContDiffOn ℝ 1 (uncurry F) (s ×ˢ univ) := hF.of_le (by exact_mod_cast by omega)
    rw [Nat.cast_add, Nat.cast_one] at hF ⊢
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun p hp =>
      (hasFDerivAt_integral hs hk h0 h1 hp).1.differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    set D : P → G → P →L[ℝ] E := fun p y =>
      (fderiv ℝ (uncurry F) (p, y)).comp (ContinuousLinearMap.inl ℝ P G) with hD
    have hDe : ∀ p ∈ s, ∀ y, fderiv ℝ (fun q => F q y) p = D p y :=
      fun p hp y => (fderiv_slice hs h1 hp y).fderiv
    have hD0 : ∀ p ∈ s, ∀ y ∉ k, D p y = 0 := by
      intro p hp y hy
      rw [← hDe p hp]
      have he : (fun q => F q y) =ᶠ[𝓝 p] fun _ => (0 : E) := by
        filter_upwards [hs.mem_nhds hp] with q hq using h0 q hq y hy
      rw [he.fderiv_eq]
      simp
    refine (ih hD0 (contDiffOn_partial hs hF le_rfl)).congr fun p hp => ?_
    rw [(hasFDerivAt_integral hs hk h0 h1 hp).1.fderiv]
    exact integral_congr_ae (ae_of_all _ fun y => hDe p hp y)

end SigmaModel.CompactParamIntegral
