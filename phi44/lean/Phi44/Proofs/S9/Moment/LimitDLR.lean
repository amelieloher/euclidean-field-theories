module

public import Phi44.Proofs.S9.Moment.Periodic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Gibbs equations are preserved by the limits in Lemma 9.1, paper line 2745. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44.Proofs.Moment

private theorem specification_eq_graphLaw {g : ℝ} (hg : 0 < g) (m a : ℝ)
    (V : Finset Site) (φ : Field) : specification g m a V φ = graphLaw latticeStep V g m a φ :=
  specification_as_tilt hg m a V φ

private noncomputable def specificationKernel {g : ℝ} (hg : 0 < g) (m a : ℝ)
    (V : Finset Site) : Kernel Field Field where
  toFun := specification g m a V
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hF : Measurable (A.indicator (1 : Field → ℝ≥0∞)) := measurable_const.indicator hA
    simp_rw [← lintegral_indicator_one hA, specification_eq_graphLaw hg]
    exact graphLaw_lintegral_measurable latticeStep V hg m a hF

private theorem specificationKernel_markov (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (V : Finset Site) : IsMarkovKernel (specificationKernel hg m a V) := by
  constructor
  intro φ
  change IsProbabilityMeasure (specification g m a V φ)
  rw [← dataSpecification_uniform]
  exact ((h g hg).1 (SiteData.uniform m a) V φ).1

private noncomputable def resample (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (V : Finset Site) (P : ProbabilityMeasure Field) : ProbabilityMeasure Field := by
  let k := specificationKernel hg m a V
  let : IsMarkovKernel k := specificationKernel_markov h hg m a V
  exact ⟨(k ∘ₖ Kernel.const Unit (P : Measure Field)) (), inferInstance⟩

private theorem resample_lintegral (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (V : Finset Site) (P : ProbabilityMeasure Field) {F : Field → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ φ, F φ ∂(resample h hg m a V P : Measure Field) =
      ∫⁻ φ, (∫⁻ χ, F χ ∂specification g m a V φ) ∂(P : Measure Field) := by
  exact Kernel.lintegral_comp _ _ _ hF

private theorem resample_integral (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (m a : ℝ) (V : Finset Site) (P : ProbabilityMeasure Field) (F : BoundedContinuousFunction Field ℝ) :
    ∫ φ, F φ ∂(resample h hg m a V P : Measure Field) =
      ∫ φ, (∫ χ, F χ ∂specification g m a V φ) ∂(P : Measure Field) := by
  let : IsMarkovKernel (specificationKernel hg m a V) := specificationKernel_markov h hg m a V
  have hi : Integrable (fun φ => F φ) ((specificationKernel hg m a V ∘ₖ
      Kernel.const Unit (P : Measure Field)) ()) := F.integrable (μ := (resample h hg m a V P : Measure Field))
  exact Kernel.integral_comp hi

private theorem uniform_tight_of_weak {P : ℕ → ProbabilityMeasure Field}
    {γ : ProbabilityMeasure Field} (hlim : Tendsto P atTop (𝓝 γ)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K : Set Field, IsCompact K ∧ ∀ n, (P n : Measure Field) Kᶜ ≤ δ := by
  let := TopologicalSpace.upgradeIsCompletelyPseudoMetrizable Field
  have hc : IsCompact (closure (Set.range P)) :=
    hlim.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  obtain ⟨K, hK, hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht δ hδ
  exact ⟨K, hK, fun n => hbound _ ⟨P n, Set.mem_range_self n, rfl⟩⟩

private theorem tendsto_integral_param {P : ℕ → ProbabilityMeasure Field} {γ : ProbabilityMeasure Field}
    (hlim : Tendsto P atTop (𝓝 γ)) {p : ℕ → ℝ × ℝ} {a : ℝ × ℝ}
    (hp : Tendsto p atTop (𝓝 a)) {H : (ℝ × ℝ) × Field → ℝ} (hH : Continuous H)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |H x| ≤ C) :
    Tendsto (fun n => ∫ φ, H (p n, φ) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ φ, H (a, φ) ∂(γ : Measure Field))) := by
  have hcont (b : ℝ × ℝ) : Continuous (fun φ => H (b, φ)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  let f (b : ℝ × ℝ) : BoundedContinuousFunction Field ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun φ => H (b, φ), hcont b⟩ (2 * C) (fun x y => by
      change dist (H (b, x)) (H (b, y)) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith only [hbound (b, x), hbound (b, y)]))
  have hf : Tendsto (fun n => ∫ φ, H (a, φ) ∂(P n : Measure Field)) atTop
      (𝓝 (∫ φ, H (a, φ) ∂(γ : Measure Field))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (f a)
  suffices he : Tendsto (fun n =>
      (∫ φ, H (p n, φ) ∂(P n : Measure Field)) - ∫ φ, H (a, φ) ∂(P n : Measure Field)) atTop (𝓝 0) by
    simpa only [zero_add, sub_add_cancel] using he.add hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * C + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK, hsmall⟩ := uniform_tight_of_weak hlim (ENNReal.ofReal_pos.mpr hδ)
  have hK' : ∀ᶠ b in 𝓝 a, ∀ φ ∈ K, |H (b, φ) - H (a, φ)| < ε / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun φ _ => ?_
    have hc : Continuous (fun x : (ℝ × ℝ) × Field => |H x - H (a, x.2)|) :=
      (hH.sub ((hcont a).comp continuous_snd)).abs
    exact (tendsto_order.1 (hc.continuousAt (x := (a, φ)))).2 (ε / 2) (by
      simp only [sub_self, abs_zero]; positivity)
  have herr : 2 * C * δ < ε / 2 := by
    calc
      2 * C * δ = (2 * C * ε) / (4 * C + 1) := by dsimp only [δ]; ring
      _ < ε / 2 := (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hε])
  filter_upwards [hp.eventually hK'] with n hn
  let ν : Measure Field := P n
  let d (φ : Field) := H (p n, φ) - H (a, φ)
  have hfi (b : ℝ × ℝ) : Integrable (fun φ => H (b, φ)) ν := (f b).integrable (μ := ν)
  have hdi : Integrable d ν := (hfi (p n)).sub (hfi a)
  have hd (φ : Field) : |d φ| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith only [hbound (p n, φ), hbound (a, φ)])
  have hμ (A : Set Field) : ν.real A ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (by rw [← measure_univ (μ := ν)]; exact measure_mono (subset_univ _))
  have hμc : ν.real Kᶜ ≤ δ := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hδ.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall n)
  have h₁ : ∫ φ in K, |d φ| ∂ν ≤ ε / 2 :=
    (setIntegral_mono_on hdi.abs.integrableOn (integrable_const _).integrableOn hK.isClosed.measurableSet
      (fun φ hφ => (hn φ hφ).le)).trans (by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (hμ K))
  have h₂ : ∫ φ in Kᶜ, |d φ| ∂ν ≤ 2 * C * δ :=
    (setIntegral_mono hdi.abs.integrableOn (integrable_const _).integrableOn hd).trans (by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hμc (by positivity))
  rw [Real.dist_eq, sub_zero, ← integral_sub (hfi (p n)) (hfi a)]
  change |∫ φ, d φ ∂ν| < ε
  refine abs_integral_le_integral_abs.trans_lt ?_
  rw [← integral_add_compl hK.isClosed.measurableSet hdi.abs]
  linarith only [h₁, h₂, herr]

/-- Cylinder observables determine the DLR equality. -/
theorem gibbs_of_weak_resampling (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    {P : ℕ → ProbabilityMeasure Field} {γ : ProbabilityMeasure Field}
    (hlim : Tendsto P atTop (𝓝 γ)) {lam a : ℝ} {lamk ak : ℕ → ℝ}
    (hl : Tendsto lamk atTop (𝓝 lam)) (ha : Tendsto ak atTop (𝓝 a))
    (hresample : ∀ (V S : Finset Site) (F : Field → ℝ≥0∞), Measurable F →
      (∀ φ ξ, (∀ x ∈ S, φ x = ξ x) → F φ = F ξ) → ∀ᶠ n in atTop,
      ∫⁻ φ, F φ ∂(P n : Measure Field) =
        ∫⁻ φ, (∫⁻ χ, F χ ∂specification g (lamk n) (ak n) V φ) ∂(P n : Measure Field)) :
    IsGibbs g lam a γ := by
  refine ⟨inferInstance, fun V A hA => ?_⟩
  let ν := resample h hg lam a V γ
  have heq : (γ : Measure Field) = (ν : Measure Field) := by
    let Q (S : Finset Site) := (γ : Measure Field).map (S.restrict)
    have hγ : IsProjectiveLimit (γ : Measure Field) Q := fun _ => rfl
    have hν : IsProjectiveLimit (ν : Measure Field) Q := by
      intro S
      have hm : Measurable (S.restrict : Field → (S → ℝ)) :=
        Measurable.of_eval fun x => measurable_pi_apply (x : Site)
      have : IsProbabilityMeasure ((ν : Measure Field).map S.restrict) :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
      have : IsProbabilityMeasure (Q S) :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      have hc : Continuous (S.restrict : Field → (S → ℝ)) :=
        continuous_pi fun x => (continuous_apply (x : Site) : Continuous (fun φ : Field => φ x))
      let r : ContinuousMap Field (S → ℝ) := ⟨S.restrict, hc⟩
      let F := f.compContinuous r
      have hF (φ ξ : Field) (hf : ∀ x ∈ S, φ x = ξ x) : F φ = F ξ :=
        congrArg f (funext fun x : S => hf x x.property)
      have hplus := hresample V S (fun φ => ENNReal.ofReal (F φ))
        F.continuous.measurable.ennreal_ofReal (fun φ ξ h => congrArg ENNReal.ofReal (hF φ ξ h))
      have hminus := hresample V S (fun φ => ENNReal.ofReal (-F φ))
        F.continuous.measurable.neg.ennreal_ofReal (fun φ ξ h => congrArg (fun r => ENNReal.ofReal (-r)) (hF φ ξ h))
      let H (p : (ℝ × ℝ) × Field) := ∫ χ, F χ ∂specification g p.1.1 p.1.2 V p.2
      have hH : Continuous H := continuous_specification_test hg V F
      have hbound (p : (ℝ × ℝ) × Field) : |H p| ≤ ‖F‖ :=
        specification_test_bound h hg _ _ _ _ _
      have hleft := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) F
      have hright := tendsto_integral_param hlim (hl.prodMk_nhds ha) hH (norm_nonneg _) hbound
      have hsame : ∀ᶠ n in atTop, (∫ φ, F φ ∂(P n : Measure Field)) =
          ∫ φ, H ((lamk n, ak n), φ) ∂(P n : Measure Field) := by
        filter_upwards [hplus, hminus] with n hpn hmn
        let R := resample h hg (lamk n) (ak n) V (P n)
        rw [← resample_lintegral h hg (lamk n) (ak n) V (P n) F.continuous.measurable.ennreal_ofReal] at hpn
        have hFm : Measurable (fun φ => ENNReal.ofReal (-F φ)) :=
          F.continuous.measurable.neg.ennreal_ofReal
        rw [← resample_lintegral h hg (lamk n) (ak n) V (P n) hFm] at hmn
        have hI : (∫ φ, F φ ∂(P n : Measure Field)) = ∫ φ, F φ ∂(R : Measure Field) := by
          rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (F.integrable (μ := (P n : Measure Field))),
            integral_eq_lintegral_pos_part_sub_lintegral_neg_part (F.integrable (μ := (R : Measure Field))),
            hpn, hmn]
        exact hI.trans (resample_integral h hg (lamk n) (ak n) V (P n) F)
      have hi := tendsto_nhds_unique_of_eventuallyEq hleft hright hsame
      have hI : (∫ φ, F φ ∂(ν : Measure Field)) = ∫ φ, F φ ∂(γ : Measure Field) :=
        (resample_integral h hg lam a V γ F).trans hi.symm
      change (∫ z, f z ∂(ν : Measure Field).map S.restrict) = ∫ z, f z ∂(γ : Measure Field).map S.restrict
      rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
        integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
      exact hI
    exact hγ.unique hν
  calc
    (γ : Measure Field) A = (ν : Measure Field) A := congrArg (fun μ : Measure Field => μ A) heq
    _ = _ := ?_
  change ((specificationKernel hg lam a V ∘ₖ Kernel.const Unit (γ : Measure Field)) ()) A = _
  rw [Kernel.comp_apply' _ _ _ hA]
  rfl

theorem lattice_gibbs_of_weak (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    {γ : ProbabilityMeasure Field} {lam a : ℝ} {lamk ak : ℕ → ℝ}
    {Uk : ℕ → Finset Site} {ηk : ℕ → Field}
    (hlim : Tendsto (latticeProb h hg lamk ak Uk ηk) atTop (𝓝 γ))
    (hU : ∀ x, ∀ᶠ n in atTop, x ∈ Uk n)
    (hl : Tendsto lamk atTop (𝓝 lam)) (ha : Tendsto ak atTop (𝓝 a)) :
    IsGibbs g lam a γ := by
  refine gibbs_of_weak_resampling h hg hlim hl ha fun V _ F hF _ => ?_
  have hV : ∀ᶠ n in atTop, V ⊆ Uk n :=
    (eventually_all_finset V).mpr (fun x _ => hU x)
  filter_upwards [hV] with n hn
  change (∫⁻ φ, F φ ∂specification g (lamk n) (ak n) (Uk n) (ηk n)) =
    ∫⁻ φ, (∫⁻ χ, F χ ∂specification g (lamk n) (ak n) V φ) ∂specification g (lamk n) (ak n) (Uk n) (ηk n)
  simp_rw [specification_eq_graphLaw hg]
  exact graphLaw_resampling latticeStep hn hg _ _ _ hF

theorem torus_gibbs_of_weak (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    {γ : ProbabilityMeasure Field} {lam a : ℝ} {lamk ak : ℕ → ℝ} {Nk : ℕ → ℕ}
    (hlim : Tendsto (periodicProb h hg lamk ak Nk) atTop (𝓝 γ))
    (hN : Tendsto Nk atTop atTop)
    (hl : Tendsto lamk atTop (𝓝 lam)) (ha : Tendsto ak atTop (𝓝 a)) :
    IsGibbs g lam a γ := by
  refine gibbs_of_weak_resampling h hg hlim hl ha fun V S F hF hS => ?_
  filter_upwards [modSite_injOn_eventually Nk hN (neighbourhood V ∪ S)] with n hn
  exact torus_resampling (Nk n + 1) V S hn hg (lamk n) (ak n) hF hS

end Phi44.Proofs.Moment
