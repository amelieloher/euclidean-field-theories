module

public import KPZ.Proofs.Sec07.Ordered.Translation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Freezing the future against a weight from the first interval. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {μ : Measure Height}

theorem ordered_predict_fiber [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {F : Height × Ω → ℝ} (hL : MemLp F 2 (μ.prod P))
    (p : Lp ℝ 2 μ)
    (hp : ∀ f : Lp ℝ 2 μ, ⟪f, p⟫_ℝ = ∫ z, f z.1 * F z ∂μ.prod P) :
    (fun x : Height => p x) =ᵐ[μ] (fun x => ∫ ω, F (x, ω) ∂P) := by
  have hpL := (Lp.memLp p).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hFL := hL.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply hpL.ae_eq_of_forall_setIntegral_eq _ _ hFL.integral_prod_left
  intro s hs hfinite
  let f : Lp ℝ 2 μ := indicatorConstLp 2 hs hfinite.ne 1
  have hf : (fun x : Height => f x) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hind (x : Height) (r : Height → ℝ) :
      s.indicator (fun _ => (1 : ℝ)) x * r x = s.indicator r x := by
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, one_mul]
    · simp only [Set.indicator_of_notMem hx, zero_mul]
  have hpair := hp f
  rw [realLp_inner_eq_integral] at hpair
  have hleft : (∫ x, f x * p x ∂μ) = ∫ x in s, p x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx, hind]
  have hprod : Integrable (fun z : Height × Ω => f z.1 * F z) (μ.prod P) :=
    integrable_mul_of_memLp_two ((Lp.memLp f).comp_measurePreserving measurePreserving_fst) hL
  rw [hleft, integral_prod _ hprod] at hpair
  simp_rw [integral_const_mul] at hpair
  calc
    _ = ∫ x, f x * (∫ y, F (x, y) ∂P) ∂μ := hpair
    _ = _ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
      exact hind x (fun y => ∫ ω, F (y, ω) ∂P)

private theorem ordered_weighted_freeze [IsProbabilityMeasure P] {A B : Type}
    [MeasurableSpace A] [MeasurableSpace B] {D : Ω → A} {N : Ω → B}
    (hD : Measurable D) (hN : Measurable N) (hind : IndepFun D N P)
    {R : A × B → ℝ} (hR : Measurable R)
    (hint : Integrable (fun ω => R (D ω, N ω)) P) :
    (∫ ω, R (D ω, N ω) ∂P) = ∫ ω, ∫ ω', R (D ω, N ω') ∂P ∂P := by
  let ν := P.map N
  have hmap : MeasurePreserving (fun ω => (D ω, N ω)) P ((P.map D).prod ν) :=
    ⟨hD.prodMk hN, (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hN.aemeasurable).1 hind⟩
  have hν : MeasurePreserving N P ν := ⟨hN, rfl⟩
  have : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 inferInstance
  have hRprod : Integrable R ((P.map D).prod ν) :=
    (hmap.integrable_comp hR.aestronglyMeasurable).1 hint
  have hf (x : A) : (∫ y, R (x, y) ∂ν) = ∫ y, R (x, N y) ∂P :=
    (ordered_integral_preserving hν (hR.comp measurable_prodMk_left)).symm
  have hinner : Measurable (fun x : A => ∫ y, R (x, y) ∂ν) :=
    hR.stronglyMeasurable.integral_prod_right'.measurable
  calc
    _ = ∫ z, R z ∂(P.map D).prod ν := ordered_integral_preserving hmap hR
    _ = ∫ x, ∫ y, R (x, y) ∂ν ∂P.map D := integral_prod R hRprod
    _ = ∫ ω, ∫ y, R (D ω, y) ∂ν ∂P :=
      (ordered_integral_preserving ⟨hD, rfl⟩ hinner).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun ω => hf (D ω))

theorem ordered_weighted_freeze_sigma [IsProbabilityMeasure P] {A : Type} [MeasurableSpace A]
    {D : Ω → A} (hD : Measurable D)
    {M : MeasurableSpace Ω} (hM : M ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap D inferInstance) M P)
    {R : A × Ω → ℝ} (hR : Measurable[(inferInstance : MeasurableSpace A).prod M] R)
    (hint : Integrable (fun ω => R (D ω, ω)) P) :
    (∫ ω, R (D ω, ω) ∂P) = ∫ ω, ∫ ω', R (D ω, ω') ∂P ∂P := by
  have hid : @Measurable Ω Ω mΩ M id := measurable_id'' hM
  have hi : @IndepFun Ω A Ω mΩ inferInstance M D id P := by
    rw [@IndepFun_iff_Indep Ω A Ω mΩ inferInstance M D id P, MeasurableSpace.comap_id]
    exact hind
  exact @ordered_weighted_freeze Ω mΩ P _ A Ω _ M D id hD hid hi R hR hint

end KPZ.OrderedProof
