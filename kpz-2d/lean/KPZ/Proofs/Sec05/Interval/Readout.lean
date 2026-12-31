module

import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Proofs.Sec05.Interval.Mild
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Sec05.CountableTests
import KPZ.Proofs.Sec05.Interval.Pairs
import KPZ.Proofs.Sec05.Trial.Measure
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurable total variation

The signed terminal coefficients are differences of two finite measures.
The countable tests in Step 1 of the proof of Proposition 5.15 then give a measurable readout.
-/

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

private theorem weighted_readout {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] (κ : Kernel Ω A) [IsMarkovKernel κ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hi : Integrable Y P) :
    ∃ νp νm : Measure A, IsFiniteMeasure νp ∧ IsFiniteMeasure νm ∧
      ∀ f : A → ℝ, Measurable f → (∃ B, ∀ X, |f X| ≤ B) →
        (∫ ω, Y ω * ∫ X, f X ∂κ ω ∂P) = (∫ X, f X ∂νp) - ∫ X, f X ∂νm := by
  let ωp := P.withDensity (fun ω => ENNReal.ofReal (Y ω))
  let ωm := P.withDensity (fun ω => ENNReal.ofReal (-Y ω))
  have hfini {U : Ω → ℝ} (hU : Measurable U) (hiU : Integrable U P) :
      IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (U ω))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le_abs_self (U ω))).trans_lt
      (by simpa only [Real.enorm_eq_ofReal_abs] using (hasFiniteIntegral_iff_enorm.mp hiU.hasFiniteIntegral))
  let : IsFiniteMeasure ωp := hfini hY hi
  let : IsFiniteMeasure ωm := hfini hY.neg hi.neg
  refine ⟨(ωp ⊗ₘ κ).snd, (ωm ⊗ₘ κ).snd, inferInstance, inferInstance, ?_⟩
  intro f hf hfB
  obtain ⟨B,hB⟩ := hfB
  let F (ω : Ω) := ∫ X, f X ∂κ ω
  have hFm : Measurable F := hf.stronglyMeasurable.integral_kernel.measurable
  have hb (ω : Ω) : |F ω| ≤ B := by
    have hh := norm_integral_le_of_norm_le_const (μ := κ ω) (C := B)
      (f := f) (Eventually.of_forall fun X => Real.norm_eq_abs (f X) ▸ hB X)
    simpa [F, Real.norm_eq_abs] using hh
  have he {U : Ω → ℝ} (hU : Measurable U) [IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (U ω)))] :
      (∫ X, f X ∂((P.withDensity (fun ω => ENNReal.ofReal (U ω))) ⊗ₘ κ).snd) =
        ∫ ω, max (U ω) 0 * F ω ∂P := by
    let Q := P.withDensity (fun ω => ENNReal.ofReal (U ω))
    have hh : Integrable (fun p : Ω × A => f p.2) (Q ⊗ₘ κ) :=
      Trial.integrable_bounded (hf.comp measurable_snd) (fun p => hB p.2)
    change (∫ X, f X ∂(Q ⊗ₘ κ).snd) = _
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
      Measure.integral_compProd hh]
    change (∫ ω, F ω ∂Q) = _
    rw [integral_withDensity_eq_integral_toReal_smul hU.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hiP := hi.pos_part.mul_bdd hFm.aestronglyMeasurable (ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs] using hb ω)
  have hiM := hi.neg_part.mul_bdd hFm.aestronglyMeasurable (ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs] using hb ω)
  change _ = (∫ X, f X ∂(ωp ⊗ₘ κ).snd) - ∫ X, f X ∂(ωm ⊗ₘ κ).snd
  have hneg : (∫ X, f X ∂(ωm ⊗ₘ κ).snd) = ∫ ω, max (-Y ω) 0 * F ω ∂P := he hY.neg
  rw [he hY, hneg]
  change (∫ ω, Y ω * F ω ∂P) =
    (∫ ω, max (Y ω) 0 * F ω ∂P) - ∫ ω, max (-Y ω) 0 * F ω ∂P
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans (integral_sub hiP hiM)
  by_cases h : 0 ≤ Y ω
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_mul, sub_zero]
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    ring

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

public theorem measurable_readout (hd : 0 < d) (hv : 0 ≤ v) (hl : 1 ≤ l)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) {D : ℕ → ℝ} (hD : ∀ j, 0 < D j)
    (n i c : ℕ) (hi : ∀ᵐ h ∂μ, Integrable (fun ω =>
      coefficient c (valueAlong η d v ξ (s+T) T h 0 ω)) P) :
    AEMeasurable (fun h : Height => ⨆ f ∈ unitTests l n,
      ‖(∫ ω, coefficient c (valueAlong η d v ξ (s+T) T h 0 ω) *
          ∫ X, f X ∂Measure.pi (fun _ => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P) -
        trialIntegral η d v l s D T i c h f‖ₑ) μ := by
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨N, hN, heN⟩ := Trial.endpoint_product hl₀ hlt hs n
  obtain ⟨νp, νm, _, _, htrial⟩ := trialMeasure η d v l hd hv hl hlt s T D hs hT hD n i c
  obtain ⟨G, hG, hEq⟩ := (countableTests l n hl₀ hlt).1
  let H (q : Height × Ω) := flow η d v ξ 0 T q.1 q.2
  let Y (q : Height × Ω) := coefficient c (valueAlong η d v ξ (s+T) T q.1 0 q.2)
  have hflow := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT
  have hH : Measurable H := hflow.1
  have hY : Measurable Y := (coefficient_smooth c).continuous.measurable.comp (by
    unfold valueAlong
    have hm := Foundations.maximiserMeasurable.1
    rw [add_sub_cancel_right]
    exact (hm.comp ((measurable_const.prodMk hH).prodMk measurable_const)).sub
      (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_const)))
  let Z (h : Height) (f : (Fin n → Plane) → ℝ) :=
    (∫ ω, Y (h,ω) * ∫ X, f X ∂N (H (h,ω)) ∂P) -
      ((∫ X, f X ∂νp h) - ∫ X, f X ∂νm h)
  let Q (h : Height) := ⨆ a, ‖Z h (G a)‖ₑ
  have hQ : Measurable Q := by
    apply Measurable.iSup
    intro a
    have hg := (hG a).1.1.stronglyMeasurable
    have hN' : Measurable (fun h => ∫ X, G a X ∂N h) := hg.integral_kernel.measurable
    have hνp : Measurable (fun h => ∫ X, G a X ∂νp h) := hg.integral_kernel.measurable
    have hνm : Measurable (fun h => ∫ X, G a X ∂νm h) := hg.integral_kernel.measurable
    have hm : Measurable (fun q => Y q * ∫ X, G a X ∂N (H q)) := hY.mul (hN'.comp hH)
    exact (hm.stronglyMeasurable.integral_prod_right'.measurable.sub (hνp.sub hνm)).enorm

  refine hQ.aemeasurable.congr ?_
  filter_upwards [hμ.2.1, hi] with h hh hih
  have hhH : ∀ᵐ ω ∂P, IsPeriodic l (H (h,ω)) :=
    hflow.2.2.1.mono fun ω hω => (hω h hh.1).1
  let κ := N.comap (fun ω => H (h,ω)) (hH.comp measurable_prodMk_left)
  have hκ : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (N.comap _ _))
  obtain ⟨Ap, Am, _, _, hAp⟩ :=
    weighted_readout κ (hY.comp measurable_prodMk_left) hih
  have he (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) :
      Z h f = (∫ X, f X ∂(Ap + νm h)) - ∫ X, f X ∂(Am + νp h) := by
    obtain ⟨hfM, hfP, hfB⟩ := hf
    have he := hAp f hfM ⟨1,hfB⟩
    simp only [Function.comp_apply] at he
    unfold Z
    change (∫ ω, Y (h,ω) * ∫ X, f X ∂κ ω ∂P) - _ = _
    rw [he, integral_add_measure (Trial.integrable_bounded hfM hfB)
      (Trial.integrable_bounded hfM hfB),
      integral_add_measure (Trial.integrable_bounded hfM hfB) (Trial.integrable_bounded hfM hfB)]
    ring
  have hz (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) :
      Z h f = (∫ ω, Y (h,ω) * ∫ X, f X
          ∂Measure.pi (fun _ => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P) -
        trialIntegral η d v l s D T i c h f := by
    unfold Z
    rw [htrial h hh.1 f hf.1 ⟨1,hf.2.2⟩ hf.2.1]
    congr 1
    apply integral_congr_ae
    filter_upwards [hhH] with ω hω
    rw [heN _ hω]
  change Q h = _
  dsimp only [Q]
  simp_rw [fun a => he (G a) (hG a).1]
  rw [← hEq _ _ inferInstance inferInstance]
  apply iSup_congr
  intro f
  apply iSup_congr
  intro hf
  rw [← he f hf, hz f hf]

end KPZ.Interval
