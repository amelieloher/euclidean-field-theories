module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Sec08.Tails
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Second moments from the sampled-path tail

The position input to the entropy estimate in
Step 4 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.LongFlat

private theorem mean_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ∀ t : ℝ, 0 < t → Q {ω | t < f ω} ≤ ENNReal.ofReal (C * Real.exp (-c * t))) :
    Integrable f Q ∧ (∫ ω, f ω ∂Q) ≤ C / c := by
  have hI : (∫ t in Ioi (0 : ℝ), C * Real.exp (-c * t)) = C / c := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hc), mul_zero, Real.exp_zero,
      div_neg]
    ring
  have hL : (∫⁻ ω, ENNReal.ofReal (f ω) ∂Q) ≤ ENNReal.ofReal (C / c) := by
    rw [lintegral_eq_lintegral_meas_lt Q (ae_of_all _ hn) hf.aemeasurable, ← hI,
      ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht'
      exact ht t ht'
    · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0).const_mul C
    · exact ae_of_all _ fun _ => mul_nonneg hC (Real.exp_pos _).le
  have hfin : Integrable f Q := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).2 (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (div_nonneg hC hc.le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hL

/-- At every observation time, the square of the sampled position is integrable and its mean is
bounded by a constant times `N A(N)`. -/
theorem sampledPositionSecondMoment (hpaths : SampledPathTails.Stmt) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (N u : ℝ), 2 ≤ N → u ∈ Icc 0 N →
    Integrable (fun p : Ω × Path => ‖p.2 u‖ ^ 2) (heightSampledLaw η d v P ξ N) ∧
      (∫ p : Ω × Path, ‖p.2 u‖ ^ 2 ∂heightSampledLaw η d v P ξ N) ≤
        C * N * twoEndedGrowthSize η d v P ξ N := by
  obtain ⟨D, c, hD, hc, hpaths⟩ := hpaths
  refine ⟨D / c, div_pos hD hc, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ N u hN hu
  let Q := heightSampledLaw η d v P ξ N
  let A := twoEndedGrowthSize η d v P ξ N
  let B := N * A
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hB : 0 < B := mul_pos (by linarith) (by linarith)
  let f (p : Ω × Path) := ‖p.2 u‖ ^ 2 / B
  have hfm : Measurable f := (((ContinuousMap.measurable_eval u).comp measurable_snd).norm.pow_const 2).div_const _
  have hf₀ (p : Ω × Path) : 0 ≤ f p := div_nonneg (sq_nonneg _) hB.le
  have hfTail (t : ℝ) (ht : 0 < t) : Q {p | t < f p} ≤ ENNReal.ofReal (D * Real.exp (-c * t)) := by
    have hh := (hpaths η d v ⊤ hd hv le_top Ω P ξ hξ 0 N (by linarith) 0 0).2
      (Real.sqrt t) (Real.sqrt_nonneg _)
    have hh' : Q {p | ∃ r ∈ Icc 0 N, Real.sqrt t * Real.sqrt B < ‖p.2 r‖} ≤
        ENNReal.ofReal (D * Real.exp (-c * t)) := by
      simpa only [Q, heightSampledLaw, B, A, zero_add, sub_zero, sub_self, smul_zero, Real.sq_sqrt ht.le]
        using hh
    refine (measure_mono ?_).trans hh'
    intro p hp
    have hpt : t * B < ‖p.2 u‖ ^ 2 := (lt_div_iff₀ hB).1 hp
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_mul ht.le, Real.sqrt_lt (by positivity) (norm_nonneg _)]
    exact hpt
  obtain ⟨hint, hmean⟩ := mean_le_of_exp_tail (Q := Q) hfm hf₀ hD.le hc hfTail
  have he (p : Ω × Path) : B * f p = ‖p.2 u‖ ^ 2 := by dsimp only [f]; field_simp
  have hint' : Integrable (fun p : Ω × Path => ‖p.2 u‖ ^ 2) Q :=
    (hint.const_mul B).congr (ae_of_all _ he)
  refine ⟨hint', ?_⟩
  change (∫ p, ‖p.2 u‖ ^ 2 ∂Q) ≤ _
  simp_rw [← he, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hmean hB.le).trans_eq (by dsimp only [B, A]; ring)

end KPZ.LongFlat
