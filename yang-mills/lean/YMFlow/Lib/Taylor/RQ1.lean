module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# x.reproduction, helper: smooth parametric integrals

`p ↦ ∫ f(p,z) dμ(z)` is `C^∞` on an open set `U` when `f` is jointly `C^∞` on `U × E` and every derivative
in `p` is dominated, uniformly on `U`, by an integrable function of `z` (induction on the order with
`hasFDerivAt_integral_of_dominated_of_fderiv_le` and `norm_iteratedFDeriv_fderiv`).

Taken from `YMFlow.M3.Proofs.Reproduction.ParamInt`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace YMFlow.Lib.Taylor

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The hypotheses of the parametric smoothness lemma for `f` on `U`. -/
def ParamHyp [MeasurableSpace E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E) (U : Set P)
    (f : P → E → F) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : P × E => f x.1 x.2) (U ×ˢ univ) ∧
    ∀ k : ℕ, ∃ g : E → ℝ, Integrable g μ ∧ ∀ᵐ z ∂μ, ∀ p ∈ U,
      ‖iteratedFDeriv ℝ k (fun p => f p z) p‖ ≤ g z

theorem hasFDerivAt_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} (hU : IsOpen U) {f : P → E → F}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : P × E => f x.1 x.2) (U ×ˢ univ))
    {p : P} (hp : p ∈ U) (z : E) :
    HasFDerivAt (fun p => f p z)
      ((fderiv ℝ (fun x : P × E => f x.1 x.2) (p, z)).comp (ContinuousLinearMap.inl ℝ P E)) p := by
  have hopen : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hd : DifferentiableAt ℝ (fun x : P × E => f x.1 x.2) (p, z) :=
    (hf.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hp, mem_univ _⟩)
  have hl : HasFDerivAt (fun p' : P => (p', z)) (ContinuousLinearMap.inl ℝ P E) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const z p)
  exact hd.hasFDerivAt.comp p hl

theorem fderiv_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} (hU : IsOpen U) {f : P → E → F}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : P × E => f x.1 x.2) (U ×ˢ univ))
    {p : P} (hp : p ∈ U) (z : E) :
    fderiv ℝ (fun p => f p z) p =
      (fderiv ℝ (fun x : P × E => f x.1 x.2) (p, z)).comp (ContinuousLinearMap.inl ℝ P E) :=
  (hasFDerivAt_slice hU hf hp z).fderiv

theorem continuous_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} {f : P → E → F}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : P × E => f x.1 x.2) (U ×ˢ univ))
    {p : P} (hp : p ∈ U) : Continuous (f p) := by
  have hc := hf.continuousOn
  have : Continuous fun z : E => (p, z) := continuous_const.prodMk continuous_id
  exact continuousOn_univ.1 (hc.comp this.continuousOn fun z _ => ⟨hp, mem_univ z⟩)

section Meas

variable [MeasurableSpace E] {μ : Measure E}

theorem paramHyp_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} (hU : IsOpen U) {f : P → E → F} (h : ParamHyp μ U f) :
    ParamHyp μ U (fun p z => fderiv ℝ (fun p => f p z) p) := by
  obtain ⟨hf, hdom⟩ := h
  have hopen : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  refine ⟨?_, fun k => ?_⟩
  · have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fderiv ℝ (fun x : P × E => f x.1 x.2)) (U ×ˢ univ) :=
      hf.fderiv_of_isOpen hopen (by simp)
    have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : P × E => (fderiv ℝ (fun x : P × E => f x.1 x.2) x).comp
          (ContinuousLinearMap.inl ℝ P E)) (U ×ˢ univ) :=
      ((ContinuousLinearMap.compL ℝ P (P × E) F).flip
        (ContinuousLinearMap.inl ℝ P E)).contDiff.comp_contDiffOn h1
    refine h2.congr fun x hx => ?_
    exact fderiv_slice hU hf hx.1 x.2
  · obtain ⟨g, hg, hb⟩ := hdom (k + 1)
    refine ⟨g, hg, hb.mono fun z hz p hp => ?_⟩
    have : ‖iteratedFDeriv ℝ k (fderiv ℝ (fun p => f p z)) p‖ =
        ‖iteratedFDeriv ℝ (k + 1) (fun p => f p z) p‖ := norm_iteratedFDeriv_fderiv
    exact this ▸ hz p hp

theorem bound_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} {f : P → E → F} (h : ParamHyp μ U f) :
    ∃ g : E → ℝ, Integrable g μ ∧ ∀ᵐ z ∂μ, ∀ p ∈ U, ‖f p z‖ ≤ g z := by
  obtain ⟨g, hg, hb⟩ := h.2 0
  exact ⟨g, hg, hb.mono fun z hz p hp => by simpa [norm_iteratedFDeriv_zero] using hz p hp⟩

theorem integrable_slice [BorelSpace E] [SecondCountableTopology E] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set P} {f : P → E → F} (h : ParamHyp μ U f) {p : P} (hp : p ∈ U) :
    Integrable (f p) μ := by
  obtain ⟨g, hg, hb⟩ := bound_zero h
  exact hg.mono' (continuous_slice h.1 hp).aestronglyMeasurable
    (hb.mono fun z hz => hz p hp)

theorem hasFDerivAt_integral [BorelSpace E] [SecondCountableTopology E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U : Set P} (hU : IsOpen U) {f : P → E → F} (h : ParamHyp μ U f)
    {p : P} (hp : p ∈ U) :
    HasFDerivAt (fun p => ∫ z, f p z ∂μ) (∫ z, fderiv ℝ (fun p => f p z) p ∂μ) p := by
  have h' := paramHyp_fderiv hU h
  obtain ⟨g, hg, hb⟩ := bound_zero h'
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hp) ?_
    (integrable_slice h hp)
    (continuous_slice (f := fun p z => fderiv ℝ (fun p => f p z) p) h'.1 hp).aestronglyMeasurable
    (hb.mono fun z hz x hx => hz x hx) hg
    (Filter.Eventually.of_forall fun z x hx => ?_)
  · filter_upwards [hU.mem_nhds hp] with x hx
    exact (continuous_slice h.1 hx).aestronglyMeasurable
  · rw [fderiv_slice hU h.1 hx z]
    exact hasFDerivAt_slice hU h.1 hx z

theorem contDiffOn_nat [BorelSpace E] [SecondCountableTopology E] : ∀ (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U : Set P}, IsOpen U → ∀ {f : P → E → F}, ParamHyp μ U f →
      ContDiffOn ℝ n (fun p => ∫ z, f p z ∂μ) U
  | 0, F, _, _, _, U, _, f, h => by
    rw [Nat.cast_zero, contDiffOn_zero]
    obtain ⟨g, hg, hb⟩ := bound_zero h
    refine continuousOn_of_dominated (fun p hp => (continuous_slice h.1 hp).aestronglyMeasurable)
      (fun p hp => hb.mono fun z hz => hz p hp) hg
      (Filter.Eventually.of_forall fun z => ?_)
    have hc := h.1.continuousOn
    have : Continuous fun p : P => (p, z) := continuous_id.prodMk continuous_const
    exact hc.comp this.continuousOn fun p hp => ⟨hp, mem_univ z⟩
  | n + 1, F, _, _, _, U, hU, f, h => by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (hasFDerivAt_integral hU h hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine (contDiffOn_nat n hU (paramHyp_fderiv hU h)).congr fun p hp => ?_
    exact (hasFDerivAt_integral hU h hp).fderiv

/-- **Smooth parametric integrals.** -/
theorem contDiffOn_integral [BorelSpace E] [SecondCountableTopology E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set P} (hU : IsOpen U) {f : P → E → F} (h : ParamHyp μ U f) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ∫ z, f p z ∂μ) U :=
  contDiffOn_infty.2 fun n => contDiffOn_nat n hU h

omit [MeasurableSpace E] in
theorem iteratedFDeriv_zero_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : P → F)
    (p : P) : iteratedFDeriv ℝ 0 g p = (continuousMultilinearCurryFin0 ℝ P F).symm (g p) := by
  ext m; simp

/-- **The derivatives of a parametric integral** are the integrals of the derivatives. -/
theorem iteratedFDeriv_integral [BorelSpace E] [SecondCountableTopology E] : ∀ (k : ℕ) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {U : Set P}, IsOpen U →
      ∀ {f : P → E → F}, ParamHyp μ U f → ∀ p ∈ U,
        iteratedFDeriv ℝ k (fun p => ∫ z, f p z ∂μ) p = ∫ z, iteratedFDeriv ℝ k (fun p => f p z) p ∂μ
  | 0, F, _, _, _, U, _, f, _, p, _ => by
    simp only [iteratedFDeriv_zero_eq]
    exact ((continuousMultilinearCurryFin0 ℝ P F).symm.toContinuousLinearEquiv.integral_comp_comm
      (fun z => f p z)).symm
  | k + 1, F, _, _, _, U, hU, f, h, p, hp => by
    have heq : fderiv ℝ (fun p => ∫ z, f p z ∂μ) =ᶠ[nhds p]
        fun p => ∫ z, fderiv ℝ (fun p => f p z) p ∂μ := by
      filter_upwards [hU.mem_nhds hp] with x hx
      exact (hasFDerivAt_integral hU h hx).fderiv
    have heq' := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq k).eq_of_nhds
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, heq',
      iteratedFDeriv_integral k hU (paramHyp_fderiv hU h) p hp]
    let L : (P [×k]→L[ℝ] P →L[ℝ] F) →ₗᵢ[ℝ] (P [×k.succ]→L[ℝ] F) :=
      (continuousMultilinearCurryRightEquiv' ℝ k P F).symm.toLinearIsometry
    refine (L.integral_comp_comm (μ := μ) (fun z => iteratedFDeriv ℝ k (fun p => fderiv ℝ (fun p => f p z) p) p)).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [L, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]

end Meas

/-! ## Slices of jointly smooth functions, and integrals over `[0,1]` -/

section Slice

variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivatives in the first variable of a jointly smooth function. -/
theorem iteratedFDeriv_slice_eq {F : P × A → Y} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (t : A)
    (k : ℕ) (p : P) :
    iteratedFDeriv ℝ k (fun p => F (p, t)) p =
      (iteratedFDeriv ℝ k F (p, t)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ P A := by
  have h1 : (fun p => F (p, t)) = (fun w => F (w + ((0 : P), t))) ∘ ContinuousLinearMap.inl ℝ P A := by
    funext p; simp
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => F (w + ((0 : P), t))) :=
    hF.comp (contDiff_id.add contDiff_const)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 p (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

theorem norm_iteratedFDeriv_slice_le {F : P × A → Y} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (t : A)
    (k : ℕ) (p : P) : ‖iteratedFDeriv ℝ k (fun p => F (p, t)) p‖ ≤ ‖iteratedFDeriv ℝ k F (p, t)‖ := by
  rw [iteratedFDeriv_slice_eq hF t k p]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h : ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℝ P A‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ P A
  calc ‖iteratedFDeriv ℝ k F (p, t)‖ * ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℝ P A‖
      ≤ ‖iteratedFDeriv ℝ k F (p, t)‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- Uniform bounds of the derivatives of the slices on compact sets. -/
theorem slice_bound {F : P × A → Y} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) {K : Set P}
    (hK : IsCompact K) {S : Set A} (hS : IsCompact S) (k : ℕ) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ t ∈ S, ‖iteratedFDeriv ℝ k (fun p => F (p, t)) p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod hS).exists_bound_of_continuousOn
    ((hF.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn)
  exact ⟨C, fun p hp t ht => (norm_iteratedFDeriv_slice_le hF t k p).trans (hC (p, t) ⟨hp, ht⟩)⟩

variable [FiniteDimensional ℝ P]

theorem paramHyp_unit {F : P × ℝ → Y} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (p₀ : P) :
    ParamHyp (volume.restrict (Ioc (0 : ℝ) 1)) (Metric.ball p₀ 1) (fun p t => F (p, t)) := by
  refine ⟨hF.contDiffOn, fun k => ?_⟩
  obtain ⟨C, hC⟩ := slice_bound hF (isCompact_closedBall p₀ 1) isCompact_Icc k
  refine ⟨fun _ => C, integrable_const C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht p hp
  exact hC p (Metric.ball_subset_closedBall hp) t (Ioc_subset_Icc_self ht)

variable [CompleteSpace Y]

/-- Integrals over `[0,1]` of jointly smooth functions are smooth. -/
theorem contDiff_integral_unit {F : P × ℝ → Y} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ∫ t in (0 : ℝ)..1, F (p, t)) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  have h := contDiffOn_integral Metric.isOpen_ball (paramHyp_unit hF p₀)
  have h' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ∫ t in (0 : ℝ)..1, F (p, t))
      (Metric.ball p₀ 1) :=
    h.congr fun p _ => intervalIntegral.integral_of_le zero_le_one
  exact h'.contDiffAt (Metric.ball_mem_nhds p₀ one_pos)

/-- The derivatives of integrals over `[0,1]` are the integrals of the derivatives. -/
theorem iteratedFDeriv_integral_unit {F : P × ℝ → Y} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (k : ℕ) (p₀ : P) :
    iteratedFDeriv ℝ k (fun p => ∫ t in (0 : ℝ)..1, F (p, t)) p₀ =
      ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun p => F (p, t)) p₀ := by
  have he : (fun p => ∫ t in (0 : ℝ)..1, F (p, t)) =
      fun p => ∫ t in Ioc (0 : ℝ) 1, F (p, t) := by
    funext p; exact intervalIntegral.integral_of_le zero_le_one
  rw [he, iteratedFDeriv_integral k Metric.isOpen_ball (paramHyp_unit hF p₀) p₀
    (Metric.mem_ball_self one_pos), intervalIntegral.integral_of_le zero_le_one]

end Slice

end YMFlow.Lib.Taylor
