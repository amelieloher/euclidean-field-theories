module

public import KPZ.Statements.Sec08.Tails
public import KPZ.Defs.Growth
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Foundations.Measurability

/-!
# Lemma 9.4: tails of one height from Lemma 8.2

Source: the proof of Lemma 9.4 ("both exceed `γ̄t - 5C₀B` with conditional
probability at least `7/8`"; "Lemma 8.2 bounds the right side by `Ce^{-cu/B}`") with
`ConcavityTails.partHeight` (Lemma 8.2): the exponential moment
`E[e^{c|𝔉-E𝔉|/A}] ≤ C` gives, by Markov's inequality, both tails of `𝔉_t` in units of `A(t)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Box

/-- Markov's inequality for an exponential moment. -/
theorem tail_of_expMoment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → ℝ}
    (hG : Measurable G) {c C A u : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hmom : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |G ω| / A)) ∂P) ≤ ENNReal.ofReal C) :
    P {ω | u < |G ω|} ≤ ENNReal.ofReal (C * Real.exp (-(c * u / A))) := by
  have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (c * |G ω| / A)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (continuous_abs.measurable.comp hG)).div_const A))
  have hsub : {ω | u < |G ω|} ⊆
      {ω | ENNReal.ofReal (Real.exp (c * u / A)) ≤
        ENNReal.ofReal (Real.exp (c * |G ω| / A))} := by
    intro ω (hω : u < |G ω|)
    show ENNReal.ofReal (Real.exp (c * u / A)) ≤ ENNReal.ofReal (Real.exp (c * |G ω| / A))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω.le hc.le) hA.le
  have h1 := mul_meas_ge_le_lintegral₀ (μ := P) hmeas.aemeasurable
    (ENNReal.ofReal (Real.exp (c * u / A)))
  have h2 : ENNReal.ofReal (Real.exp (c * u / A)) * P {ω | u < |G ω|} ≤ ENNReal.ofReal C :=
    le_trans (mul_le_mul' le_rfl (measure_mono hsub)) (h1.trans hmom)
  have hpos : (0 : ℝ) < Real.exp (c * u / A) := Real.exp_pos _
  have h3 : P {ω | u < |G ω|} ≤ ENNReal.ofReal C / ENNReal.ofReal (Real.exp (c * u / A)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact h2
  refine h3.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, ← Real.exp_neg]

/-- **Both tails of `𝔉_t` in units of `A(t)`** (Lemma 8.2, second part, at `s = 0`, `x = y = 0`):
above the mean by `u` with probability at most `C e^{-cu/A}`, and below the mean by `K₀ A` with
probability at most `1/16`. -/
theorem height_tails (h3 : ConcavityTails.partHeight.Stmt) :
    ∃ C c K₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < K₀ ∧
    ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ t : ℝ, 2 ≤ t →
      (∀ u : ℝ, P.real {ω | (∫ ω', twoEndedHeight η d v ξ 0 t 0 0 ω' ∂P) + u <
          twoEndedHeight η d v ξ 0 t 0 0 ω} ≤
        C * Real.exp (-(c * u / twoEndedGrowthSize η d v P ξ t))) ∧
      (15 / 16 : ℝ) ≤ P.real {ω | (∫ ω', twoEndedHeight η d v ξ 0 t 0 0 ω' ∂P) -
          K₀ * twoEndedGrowthSize η d v P ξ t ≤ twoEndedHeight η d v ξ 0 t 0 0 ω} := by
  obtain ⟨C, c, hC, hc, H⟩ := h3
  refine ⟨C, c, (|Real.log (16 * C)| + 1) / c, hC, hc, by positivity, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ t ht
  have hmeasF : Measurable (twoEndedHeight η d v ξ 0 t 0 0) :=
    KPZ.Rough.measurable_height hd hv.le (by simp) hξ.toIsWhiteNoise (by linarith) 0 0
  have hmom := (H η d v ⊤ hd hv (by simp) Ω P ξ hξ 0 t (by linarith) 0 0).2.1
  simp only [sub_zero] at hmom
  set F := twoEndedHeight η d v ξ 0 t 0 0 with hF
  set M := ∫ ω', F ω' ∂P with hM
  set A := twoEndedGrowthSize η d v P ξ t with hA
  have hA1 : 1 ≤ A := by
    rw [hA, twoEndedGrowthSize]; linarith [Real.sqrt_nonneg (variance F P)]
  have hApos : 0 < A := by linarith
  have hG : Measurable fun ω => F ω - M := hmeasF.sub_const M
  have hT := fun u => tail_of_expMoment (P := P) (G := fun ω => F ω - M) hG hc hApos hmom (u := u)
  constructor
  · intro u
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans (hT u))
    intro ω (hω : M + u < F ω)
    show u < |F ω - M|
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have hs : MeasurableSet {ω | F ω < M - (|Real.log (16 * C)| + 1) / c * A} :=
      measurableSet_lt hmeasF measurable_const
    have hcompl : {ω | M - (|Real.log (16 * C)| + 1) / c * A ≤ F ω} =
        {ω | F ω < M - (|Real.log (16 * C)| + 1) / c * A}ᶜ := by
      ext ω; simp
    have hle : P.real {ω | F ω < M - (|Real.log (16 * C)| + 1) / c * A} ≤ 1 / 16 := by
      have h1 := hT ((|Real.log (16 * C)| + 1) / c * A)
      have h2 : P.real {ω | F ω < M - (|Real.log (16 * C)| + 1) / c * A} ≤
          C * Real.exp (-(c * ((|Real.log (16 * C)| + 1) / c * A) / A)) := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans h1)
        intro ω (hω : F ω < M - (|Real.log (16 * C)| + 1) / c * A)
        show _ < |F ω - M|
        exact lt_of_lt_of_le (by linarith) (neg_le_abs (F ω - M))
      refine h2.trans ?_
      have h3 : c * ((|Real.log (16 * C)| + 1) / c * A) / A = |Real.log (16 * C)| + 1 := by
        field_simp
      rw [h3]
      have h4 : Real.exp (-(|Real.log (16 * C)| + 1)) ≤ (16 * C)⁻¹ := by
        calc Real.exp (-(|Real.log (16 * C)| + 1)) ≤ Real.exp (-Real.log (16 * C)) :=
              Real.exp_le_exp.2 (by linarith [le_abs_self (Real.log (16 * C))])
          _ = (16 * C)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      calc C * Real.exp (-(|Real.log (16 * C)| + 1)) ≤ C * (16 * C)⁻¹ :=
            mul_le_mul_of_nonneg_left h4 hC.le
        _ = 1 / 16 := by field_simp
    rw [hcompl, probReal_compl_eq_one_sub hs]
    linarith

end KPZ.Box
