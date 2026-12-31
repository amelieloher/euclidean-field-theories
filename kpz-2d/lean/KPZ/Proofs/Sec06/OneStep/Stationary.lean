module

public import KPZ.Statements.Sec05.Interval
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Sec05.Trial.Measure
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
Stationary averaging of a single test in Proposition 5.15.
-/

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal

namespace KPZ.OneStep

public theorem integral_stationary_bounded {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {t : ℝ} (ht : 0 ≤ t) (F : Height → ℝ) (hF : Measurable F) {B : ℝ}
    (hB : ∀ h, |F h| ≤ B)
    (hconst : ∀ (h : Height), IsPeriodic l h → ∀ c : ℝ, F (h + ContinuousMap.const Plane c) = F h) :
    (∫ h, ∫ ω, F (flow η d v ξ 0 t h ω) ∂P ∂μ) = ∫ h, F h ∂μ := by
  let : IsProbabilityMeasure μ := hμ.1
  let H (p : Height × Ω) := flow η d v ξ 0 t p.1 p.2
  have hH : Measurable H := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1
  have hm : Measurable (fun p => F (H p)) := hF.comp hH
  have hFint := Trial.integrable_bounded hF hB (μ := μ)
  have hi := Trial.integrable_bounded hm (fun p => hB (H p)) (μ := μ.prod P)
  have hei (G : Height → ℝ) (hG : Measurable G)
      (hGp : ∀ h, 0 ≤ G h) (hGi : Integrable (fun p => G (H p)) (μ.prod P))
      (hGc : ∀ (h : Height), IsPeriodic l h → ∀ c : ℝ, G (h + ContinuousMap.const Plane c) = G h) :
      (∫ h, ∫ ω, G (flow η d v ξ 0 t h ω) ∂P ∂μ) = ∫ h, G h ∂μ := by
    have hh := Energy.lintegral_stationary_observable Foundations.stationaryKernel
      hd hv hdl hlt hμ hξ ht hG.ennreal_ofReal
      (fun h hh c => congrArg ENNReal.ofReal (hGc h hh c))
    have hgH : Measurable (fun p => ENNReal.ofReal (G (H p))) := (hG.comp hH).ennreal_ofReal
    change (∫ h, ∫ ω, G (H (h,ω)) ∂P ∂μ) = _
    rw [← integral_prod _ hGi, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => hGp (H p))
      (hG.comp hH).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hGp) hG.aestronglyMeasurable,
      lintegral_prod _ hgH.aemeasurable, hh]
  let Fp (h : Height) := max (F h) 0
  let Fm (h : Height) := max (-F h) 0
  have hp := hei Fp (hF.max measurable_const) (fun _ => le_max_right _ _) hi.pos_part
    (fun h hh c => congrArg (fun z : ℝ => max z 0) (hconst h hh c))
  have hn := hei Fm (hF.neg.max measurable_const) (fun _ => le_max_right _ _) hi.neg_part
    (fun h hh c => congrArg (fun z : ℝ => max (-z) 0) (hconst h hh c))
  have hdecomp (h : Height) : Fp h - Fm h = F h := by
    dsimp [Fp, Fm]
    by_cases hz : 0 ≤ F h
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · rw [max_eq_right (le_of_not_ge hz), max_eq_left (neg_nonneg.mpr (le_of_not_ge hz)),
        zero_sub, neg_neg]
  have hp' := (integral_prod (fun p => Fp (H p)) hi.pos_part).trans hp
  have hn' := (integral_prod (fun p => Fm (H p)) hi.neg_part).trans hn
  change (∫ h, ∫ ω, F (H (h,ω)) ∂P ∂μ) = _
  rw [← integral_prod _ hi]
  calc
    (∫ p, F (H p) ∂μ.prod P) =
        (∫ p, Fp (H p) ∂μ.prod P) - ∫ p, Fm (H p) ∂μ.prod P := by
      rw [← integral_sub hi.pos_part hi.neg_part]
      exact integral_congr_ae (ae_of_all _ fun p => (hdecomp (H p)).symm)
    _ = _ := by
      rw [hp', hn', ← integral_sub hFint.pos_part hFint.neg_part]
      exact integral_congr_ae (ae_of_all _ hdecomp)

private theorem measurable_probability_pi {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (κ : Kernel A E) [IsMarkovKernel κ] (n : ℕ) :
    Measurable (fun a => Measure.pi (fun _ : Fin n => κ a)) := by
  let C := Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set E | MeasurableSet s})
  have hC : generateFrom C = (inferInstance : MeasurableSpace (Fin n → E)) :=
    generateFrom_eq_pi (fun _ => generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hC.symm
    (IsPiSystem.pi fun _ : Fin n => isPiSystem_measurableSet)
  intro s hs
  obtain ⟨S,hS,rfl⟩ := hs
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => κ.measurable_coe (hS i (mem_univ i))

public theorem endpoint_product {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∃ κ : Kernel Height (Fin n → Plane), IsMarkovKernel κ ∧
      ∀ h : Height, IsPeriodic l h → κ h = Measure.pi (fun _ => maximiser s h 0) := by
  obtain ⟨κ, hκ, he⟩ := Foundations.maximiserMeasurable.2.2.2 s hs l hl hlt 0
  let ν : Kernel Height (Fin n → Plane) :=
    ⟨fun h => Measure.pi (fun _ => κ h), measurable_probability_pi κ n⟩
  refine ⟨ν, ⟨fun h => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => κ h)))⟩,
    fun h hh => ?_⟩
  change Measure.pi (fun _ : Fin n => κ h) = _
  rw [he h hh]

/-- Average the degree-zero error of Proposition 5.15 against the stationary law. -/
public theorem stationary_trial_error {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 ≤ v) (hl : 1 ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {s : ℝ} (hs : 0 < s) {D : ℕ → ℝ} (hD : ∀ j, 0 < D j) {n J : ℕ}
    (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) {E : ℝ≥0∞}
    (herr : eLpNorm (fun h : Height => ∑ c ∈ Finset.range (0 + 1), ⨆ g ∈ unitTests l n,
      ‖(∫ ω, valueAlong η d v ξ (s + 1) 1 h 0 ω ^ c / (Nat.factorial c : ℝ) *
        ∫ X, g X ∂(Measure.pi fun _ => maximiser s (flow η d v ξ 0 1 h ω) 0) ∂P) -
      trialIntegral η d v l s D 1 J c h g‖ₑ) 1 μ ≤ E) :
    ENNReal.ofReal |(∫ h, ∫ X, f X ∂(Measure.pi fun _ => maximiser s h 0) ∂μ) -
      ∫ h, trialIntegral η d v l s D 1 J 0 h f ∂μ| ≤ E := by
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨κ, hκ, hκeq⟩ := endpoint_product (zero_lt_one.trans_le hl) hlt hs n
  let F (h : Height) := ∫ X, f X ∂κ h
  have hFm : Measurable F := hf.1.stronglyMeasurable.integral_kernel.measurable
  have hFB (h : Height) : |F h| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := κ h)
        (ae_of_all _ fun X => (Real.norm_eq_abs (f X)).trans_le (hf.2.2 X)))
  have hFc (h : Height) (hh : IsPeriodic l h) (c : ℝ) :
      F (h + ContinuousMap.const Plane c) = F h := by
    have hh' : IsPeriodic l (h + ContinuousMap.const Plane c : Height) := by
      intro β hβ x
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, hh β hβ x]
    unfold F
    rw [hκeq _ hh', hκeq h hh,
      Energy.maximiser_add_const (zero_lt_one.trans_le hl) hlt hs hh]
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_ofReal hd₁).trans
    (by simpa only [ENNReal.ofReal_one] using hl)
  let H (p : Height × Ω) := flow η d v ξ 0 1 p.1 p.2
  have hflow := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 1 zero_le_one
  have hH : Measurable H := hflow.1
  let U (h : Height) := ∫ ω, F (H (h,ω)) ∂P
  have hU : Measurable U := (hFm.comp hH).stronglyMeasurable.integral_prod_right'.measurable
  have hUB (h : Height) : |U h| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa only [U, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P)
        (ae_of_all _ fun ω => (Real.norm_eq_abs (F (H (h,ω)))).trans_le (hFB _)))
  obtain ⟨κp, κm, hκp, hκm, htrial⟩ :=
    trialMeasure η d v l hd hv hl hlt s 1 D hs zero_le_one hD n J 0
  let V (h : Height) := (∫ X, f X ∂κp h) - ∫ X, f X ∂κm h
  have hV : Measurable V := hf.1.stronglyMeasurable.integral_kernel.measurable.sub
    hf.1.stronglyMeasurable.integral_kernel.measurable
  have hVe : V =ᵐ[μ] fun h => trialIntegral η d v l s D 1 J 0 h f :=
    hμ.2.1.mono fun h hh => (htrial h hh.1 f hf.1 ⟨1, hf.2.2⟩ hf.2.1).symm
  have hUe : U =ᵐ[μ] fun h => ∫ ω, ∫ X, f X
      ∂Measure.pi (fun _ => maximiser s (flow η d v ξ 0 1 h ω) 0) ∂P := by
    filter_upwards [hμ.2.1] with h hh
    apply integral_congr_ae
    filter_upwards [hflow.2.2.1] with ω hω
    exact congrArg (fun m => ∫ X, f X ∂m) (hκeq _ (hω _ hh.1).1)
  have hUi := Trial.integrable_bounded hU hUB (μ := μ)
  have hVi : Integrable V μ := by
    have hb (κ' : Kernel Height (Fin n → Plane)) [IsFiniteKernel κ'] :
        Integrable (fun h => ∫ X, f X ∂κ' h) μ := by
      apply Trial.integrable_bounded hf.1.stronglyMeasurable.integral_kernel.measurable
      intro h
      rw [← Real.norm_eq_abs]
      apply (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun X => (Real.norm_eq_abs (f X)).trans_le (hf.2.2 X))).trans
      rw [one_mul]
      exact ENNReal.toReal_mono κ'.bound_ne_top (κ'.measure_le_bound h Set.univ)
    exact (hb κp).sub (hb κm)
  have hFe : F =ᵐ[μ] fun h => ∫ X, f X ∂Measure.pi (fun _ => maximiser s h 0) :=
    hμ.2.1.mono fun h hh => congrArg (fun m => ∫ X, f X ∂m) (hκeq h hh.1)
  rw [← integral_congr_ae hFe, ← integral_congr_ae hVe, ← integral_stationary_bounded hd hv hdl hlt hμ hξ
    zero_le_one F hFm hFB hFc, ← integral_sub hUi hVi]
  · have hh : ∀ᵐ h ∂μ, ‖U h - V h‖ₑ ≤
        ⨆ g ∈ unitTests l n, ‖(∫ ω, ∫ X, g X
          ∂Measure.pi (fun _ => maximiser s (flow η d v ξ 0 1 h ω) 0) ∂P) -
          trialIntegral η d v l s D 1 J 0 h g‖ₑ := by
      filter_upwards [hUe, hVe] with h hu hv
      rw [hu, hv]
      exact le_iSup_of_le f (le_iSup_of_le hf le_rfl)
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul] at herr
    rw [← Real.enorm_eq_ofReal_abs]
    exact (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono_ae hh).trans (lintegral_enorm_le_eLpNorm_one.trans herr))

end KPZ.OneStep
