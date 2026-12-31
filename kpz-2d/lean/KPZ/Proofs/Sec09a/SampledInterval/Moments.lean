module

public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Sec08.Cuts.Bridge
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Moments under the sampled law

The noise marginal and the squared position bound used in
the proof of Lemma 9.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SampledIntervalProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v N : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

public theorem heightSampledLaw_map_fst (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) (hN : 2 ≤ N) :
    (heightSampledLaw η d v P ξ N).map Prod.fst = P := by
  obtain ⟨K, hK, he, _⟩ := SampledPath.sampledPath_fiber
    (η := η) (s := 0) (t := N) (x := 0) (y := 0) hd hv le_top hξ (by simpa only [zero_add] using hN)
  simp only [zero_add] at he
  rw [heightSampledLaw, he]
  exact Measure.fst_compProd P K

public theorem sampled_cut_positions (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {m : ℕ} (r : Fin (m + 2) → ℝ)
    (h0 : r 0 = 0) (ht : r (Fin.last (m + 1)) = N)
    (hr : StrictMono r) (hN : 2 ≤ N) :
    ∀ᵐ p ∂heightSampledLaw η d v P ξ N,
      ∀ i, cutPositions 0 0 (fun j => p.2 (r j.castSucc.succ)) i = p.2 (r i) := by
  obtain ⟨K, hK, he, hae⟩ := SampledPath.sampledPath_fiber
    (η := η) (s := 0) (t := N) (x := 0) (y := 0) hd hv le_top hξ (by simpa only [zero_add] using hN)
  have hb := CutsProof.ae_cutPositions r hr 0 0
  rw [h0, ht] at hb
  simp only [zero_add] at he
  rw [heightSampledLaw, he]
  refine Measure.ae_compProd_of_ae_ae ?_ ?_
  · rw [show {p : Ω × Path | ∀ i, cutPositions 0 0
      (fun j => p.2 (r j.castSucc.succ)) i = p.2 (r i)} =
      ⋂ i, {p : Ω × Path | cutPositions 0 0
        (fun j => p.2 (r j.castSucc.succ)) i = p.2 (r i)} by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_eq_fun
      ((CutsProof.measurable_cutPositions 0 0 i).comp
        ((CutsProof.measurable_cutValues r).comp measurable_snd))
      ((ContinuousMap.measurable_eval _).comp measurable_snd)
  · filter_upwards [hae] with ω hω
    rw [hω]
    exact (withDensity_absolutelyContinuous _ _).ae_le hb

/-- An exponential tail supplies integrability as well as a bound for the mean. -/
public theorem integrable_of_exp_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ∀ t : ℝ, 0 ≤ t → μ {x | t < f x} ≤ ENNReal.ofReal (C * Real.exp (-c * t))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C / c := by
  have he : IntegrableOn (fun t : ℝ => C * Real.exp (-c * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul C
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (C / c) := by
    rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hn) hf.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-c * t)) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun t ht' => ht t (le_of_lt ht')))
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal he
          (Eventually.of_forall fun t => mul_nonneg hC (Real.exp_pos _).le)]
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc) 0]
        simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, mul_one_div]
  have hi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using
      hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hC hc.le))

public theorem sampled_position_moment (h : SampledPathTails.Stmt) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η : Mollifier) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ),
        IsRegularWhiteNoise ⊤ ξ P → ∀ d v : ℝ, 0 < d → 0 < v →
        ∀ N : ℝ, 2 ≤ N → ∀ r ∈ Icc 0 N,
        Integrable (fun p : Ω × Path => ‖p.2 r‖ ^ 2) (heightSampledLaw η d v P ξ N) ∧
        (∫ p : Ω × Path, ‖p.2 r‖ ^ 2 ∂heightSampledLaw η d v P ξ N) ≤
          C * (N * twoEndedGrowthSize η d v P ξ N) := by
  obtain ⟨C, c, hC, hc, h⟩ := h
  refine ⟨C / c, div_pos hC hc, ?_⟩
  intro η Ω _ P _ ξ hξ d v hd hv N hN r hr
  let μ := heightSampledLaw η d v P ξ N
  let S := N * twoEndedGrowthSize η d v P ξ N
  have hS : 0 < S := mul_pos (by linarith) (by unfold twoEndedGrowthSize; positivity)
  have hfst : μ.map Prod.fst = P := heightSampledLaw_map_fst hd hv.le hξ.toIsWhiteNoise hN
  have : IsProbabilityMeasure μ := ⟨by
    have H := congrArg (fun ν : Measure Ω => ν univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ, measure_univ] using H⟩
  let f (p : Ω × Path) := ‖p.2 r‖ ^ 2 / S
  have hf : Measurable f :=
    (((ContinuousMap.measurable_eval r).comp measurable_snd).norm.pow_const 2).div_const _
  have hn (p : Ω × Path) : 0 ≤ f p := div_nonneg (sq_nonneg _) hS.le
  have ht (t : ℝ) (ht : 0 ≤ t) :
      μ {p | t < f p} ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := by
    have H := (h η d v ⊤ hd hv le_top Ω P ξ hξ 0 N
      (by simpa only [zero_add] using hN) 0 0).2 (Real.sqrt t) (Real.sqrt_nonneg t)
    simp only [sub_zero, smul_zero, zero_add, Real.sq_sqrt ht] at H
    have H' : μ {p | ∃ u ∈ Icc 0 N, Real.sqrt t * Real.sqrt S < ‖p.2 u‖} ≤
        ENNReal.ofReal (C * Real.exp (-c * t)) := H
    refine le_trans (measure_mono ?_) H'
    intro p hp
    refine ⟨r, hr, ?_⟩
    have hp' : t * S < ‖p.2 r‖ ^ 2 := (lt_div_iff₀ hS).1 hp
    rw [← Real.sqrt_mul ht]
    rw [← Real.sqrt_sq (norm_nonneg (p.2 r))]
    exact Real.sqrt_lt_sqrt (mul_nonneg ht hS.le) hp'
  obtain ⟨hi, hb⟩ := integrable_of_exp_tail hf hn hC.le hc ht
  have he : ∀ p : Ω × Path, S * f p = ‖p.2 r‖ ^ 2 := fun p => by
    dsimp only [f]
    field_simp
  have hi' := (hi.const_mul S).congr (Eventually.of_forall he)
  refine ⟨hi', ?_⟩
  change (∫ p, ‖p.2 r‖ ^ 2 ∂μ) ≤ C / c * S
  rw [integral_congr_ae (Eventually.of_forall fun p => (he p).symm), integral_const_mul, mul_comm S]
  exact mul_le_mul_of_nonneg_right hb hS.le

end KPZ.SampledIntervalProof
