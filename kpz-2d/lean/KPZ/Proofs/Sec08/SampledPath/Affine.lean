module

public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Gaussian tails for affine test functions of the sampled path

The Markov bound of the proof of Lemma 8.3, applied on the event that the change in height
is at most one quarter of the square of the tilt.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.SampledPath

open Foundations

private theorem exp_markov {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf : Measurable f) (b : ℝ) :
    μ {p | b < f p} ≤ ENNReal.ofReal (Real.exp (-b)) *
      ∫⁻ p, ENNReal.ofReal (Real.exp (f p)) ∂μ := by
  calc
    _ ≤ μ {p | ENNReal.ofReal (Real.exp b) ≤ ENNReal.ofReal (Real.exp (f p))} :=
      measure_mono (fun _ hp => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hp.le))
    _ ≤ _ := by
      rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos b), mul_comm, ← div_eq_mul_inv]
      exact meas_ge_le_lintegral_div hf.exp.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal_pos.mpr (Real.exp_pos b)).ne' ENNReal.ofReal_ne_top

private theorem height_diff_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) {m A c C : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hC : 0 ≤ C)
    (h₁ : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω - m| / A)) ∂P ≤ ENNReal.ofReal C)
    (h₂ : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |G ω - m| / A)) ∂P ≤ ENNReal.ofReal C)
    (b : ℝ) :
    P {ω | b < G ω - F ω} ≤ ENNReal.ofReal ((2 * C) * Real.exp (-(c * (b / 2) / A))) := by
  have ht (H : Ω → ℝ) (hH : Measurable H)
      (hm : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |H ω - m| / A)) ∂P ≤ ENNReal.ofReal C) :
      P {ω | b / 2 < |H ω - m|} ≤ ENNReal.ofReal (C * Real.exp (-(c * (b / 2) / A))) := by
    refine (measure_mono (t := {ω | c * (b / 2) / A < c * |H ω - m| / A}) ?_).trans ?_
    · intro ω hω
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hω hc) hA
    · refine (exp_markov (((hH.sub_const m).abs.const_mul c).div_const A) _).trans ?_
      rw [mul_comm C, ENNReal.ofReal_mul (Real.exp_pos _).le]
      gcongr
  calc
    _ ≤ P ({ω | b / 2 < |F ω - m|} ∪ {ω | b / 2 < |G ω - m|}) := by
      apply measure_mono
      intro ω hω
      change b < G ω - F ω at hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
      linarith [le_abs_self (G ω - m), neg_le_abs (F ω - m), hn.1, hn.2]
    _ ≤ P {ω | b / 2 < |F ω - m|} + P {ω | b / 2 < |G ω - m|} := measure_union_le _ _
    _ ≤ _ := by
      have h := add_le_add (ht F hF h₁) (ht G hG h₂)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
      simpa only [two_mul, add_mul] using h

private theorem one_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Kernel Ω Path} [IsMarkovKernel K]
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    {f : Path → ℝ} (hf : Measurable f) {u : ℝ} (hu : 0 ≤ u)
    (ht : ∀ᵐ ω ∂P, (∫⁻ X, ENNReal.ofReal (Real.exp (u * f X)) ∂K ω) =
      ENNReal.ofReal (Real.exp (u ^ 2 / 2 + G ω - F ω))) :
    (P ⊗ₘ K) {p : Ω × Path | u < f p.2} ≤
      ENNReal.ofReal (Real.exp (-(u ^ 2 / 4))) + P {ω | u ^ 2 / 4 < G ω - F ω} := by
  let B : Set Ω := {ω | u ^ 2 / 4 < G ω - F ω}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hG.sub hF)
  rcases hu.eq_or_lt with he | hp
  · subst u
    simpa using
      (prob_le_one : (P ⊗ₘ K) {p : Ω × Path | 0 < f p.2} ≤ 1).trans le_self_add
  have hevent : MeasurableSet {p : Ω × Path | u < f p.2} :=
    measurableSet_lt measurable_const (hf.comp measurable_snd)
  rw [Measure.compProd_apply hevent]
  change (∫⁻ ω, K ω {X | u < f X} ∂P) ≤ _
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(u ^ 2 / 4))) + B.indicator (fun _ => 1) ω ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ht] with ω hω
      by_cases hw : ω ∈ B
      · simp only [Set.indicator_of_mem hw]
        exact prob_le_one.trans le_add_self
      · simp only [Set.indicator_of_notMem hw, add_zero]
        refine (measure_mono (t := {X | u ^ 2 < u * f X}) ?_).trans ?_
        · intro X hX
          exact (pow_two u).symm ▸ mul_lt_mul_of_pos_left hX hp
        · refine (exp_markov (hf.const_mul u) _).trans ?_
          rw [hω, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hb : G ω - F ω ≤ u ^ 2 / 4 := not_lt.mp hw
          linarith
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator hB), lintegral_const,
        measure_univ, mul_one, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul]

public theorem sampledPath_affine (h : ConcavityTails.partHeight.Stmt) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ s t : ℝ, s + 2 ≤ t → ∀ x y : Plane,
      let A : ℝ := twoEndedGrowthSize η d v P ξ (t - s)
      let Pstar : Measure (Ω × Path) := sampledLaw η d v P ξ (Set.Icc (s + 1) (t - 1)) s t
        (Kernel.const Ω (Measure.dirac (x, y)))
      ∀ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ),
        (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge s t x y) = 0 →
        (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge s t x y) = 1 →
        ∀ z : ℝ, 0 ≤ z →
          Pstar {p | z * Real.sqrt A < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|} ≤
            ENNReal.ofReal (C * Real.exp (-c * z ^ 2)) := by
  obtain ⟨C, c, hC, hc, h⟩ := h
  let c' := min (1 / 4) (c / 8)
  have hc' : 0 < c' := lt_min (by norm_num) (by positivity)
  refine ⟨2 * (1 + 2 * C), c', by positivity, hc', ?_⟩
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst x y A Pstar n r a c₀ hm hV z hz
  obtain ⟨K, hmk, he, hK⟩ := sampledPath_fiber (η := η) (x := x) (y := y) hd hv.le hdl
    hξ.toIsWhiteNoise hst
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  let u := z * Real.sqrt A
  have hu : 0 ≤ u := mul_nonneg hz (Real.sqrt_nonneg _)
  have hu2 : u ^ 2 = z ^ 2 * A := by
    rw [show u = z * Real.sqrt A from rfl, mul_pow, Real.sq_sqrt (by linarith)]
  let F := twoEndedHeight η d v ξ s t x y
  have hF := (twoEndedConvex η d v l hd hv.le hdl Ω P ξ hξ.toIsWhiteNoise s t hst).2.1 x y
  have hmom := (h η d v l hd hv hdl Ω P ξ hξ s t hst x y).2.1
  have side (aa : Fin n → Plane) (b : ℝ)
      (hm' : (∫ X, (b + ∑ k, ⟪aa k, X (r k)⟫_ℝ) ∂bridge s t x y) = 0)
      (hV' : (∫ X, (b + ∑ k, ⟪aa k, X (r k)⟫_ℝ) ^ 2 ∂bridge s t x y) = 1) :
      (P ⊗ₘ K) {p : Ω × Path | u < b + ∑ k, ⟪aa k, p.2 (r k)⟫_ℝ} ≤
        ENNReal.ofReal ((1 + 2 * C) * Real.exp (-c' * z ^ 2)) := by
    obtain ⟨ξ', hξ', ht⟩ := sampledPath_tilt hd hv.le hdl hξ hst hK n r aa b u hm' hV'
    let G := twoEndedHeight η d v ξ' s t x y
    have hG := (twoEndedConvex η d v l hd hv.le hdl Ω P ξ' hξ'.toIsWhiteNoise s t hst).2.1 x y
    have hl := twoEndedLaw η d v l hd hv.le hdl Ω P ξ hξ.toIsWhiteNoise Ω P ξ'
      hξ'.toIsWhiteNoise 1 (fun _ => s) (fun _ => t) (fun _ => x) (fun _ => y) (fun _ => hst)
    have hmap : P.map F = P.map G := by
      have ev : Measurable (fun f : Fin 1 → ℝ => f 0) := measurable_pi_apply 0
      have e := congrArg (Measure.map (fun f : Fin 1 → ℝ => f 0)) hl
      rw [Measure.map_map ev (Measurable.of_eval fun _ => hF),
        Measure.map_map ev (Measurable.of_eval fun _ => hG)] at e
      exact e
    have hmoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |G ω - (∫ ω', F ω' ∂P)| / A)) ∂P)
        ≤ ENNReal.ofReal C := by
      let g : ℝ → ℝ≥0∞ := fun w =>
        ENNReal.ofReal (Real.exp (c * |w - (∫ ω', F ω' ∂P)| / A))
      have hg : Measurable g := (((measurable_id.sub_const _).abs.const_mul c).div_const A).exp.ennreal_ofReal
      change (∫⁻ ω, g (G ω) ∂P) ≤ _
      rw [← lintegral_map hg hG, ← hmap, lintegral_map hg hF]
      exact hmom
    have hf : Measurable (fun X : Path => b + ∑ k, ⟪aa k, X (r k)⟫_ℝ) :=
      measurable_const.add (Finset.measurable_sum _ fun k _ =>
        Measurable.inner measurable_const (ContinuousMap.measurable_eval (r k)))
    refine (one_sided hF hG hf hu ht).trans ?_
    have hdiff := height_diff_tail hF hG (by linarith : 0 < A) hc hC.le hmom hmoment (u ^ 2 / 4)
    refine (add_le_add_right hdiff _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hu2]
    apply ENNReal.ofReal_le_ofReal
    have h1 : -(z ^ 2 * A / 4) ≤ -c' * z ^ 2 := by
      have hc1 : c' ≤ 1 / 4 := min_le_left _ _
      nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hA),
        mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hc1)]
    have h2 : -(c * (z ^ 2 * A / 4 / 2) / A) ≤ -c' * z ^ 2 := by
      have hc2 : c' ≤ c / 8 := min_le_right _ _
      rw [show c * (z ^ 2 * A / 4 / 2) / A = (c / 8) * z ^ 2 by
        field_simp [show A ≠ 0 by linarith]
        ring]
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hc2) (sq_nonneg z)
    calc
      _ ≤ Real.exp (-c' * z ^ 2) + (2 * C) * Real.exp (-c' * z ^ 2) :=
        add_le_add (Real.exp_le_exp.mpr h1)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity))
      _ = _ := by ring
  have hneg (X : Path) : -c₀ + ∑ k, ⟪-a k, X (r k)⟫_ℝ = -(c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) := by
    simp [Finset.sum_neg_distrib, add_comm]
  have hmneg : (∫ X, (-c₀ + ∑ k, ⟪-a k, X (r k)⟫_ℝ) ∂bridge s t x y) = 0 := by
    simp_rw [hneg, integral_neg, hm, neg_zero]
  have hVneg : (∫ X, (-c₀ + ∑ k, ⟪-a k, X (r k)⟫_ℝ) ^ 2 ∂bridge s t x y) = 1 := by
    simp_rw [hneg, neg_sq, hV]
  change (sampledLaw η d v P ξ _ s t (Kernel.const Ω (Measure.dirac (x, y))))
    {p | u < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|} ≤ _
  rw [he, show {p : Ω × Path | u < |c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ|} =
      {p | u < c₀ + ∑ k, ⟪a k, p.2 (r k)⟫_ℝ} ∪
        {p | u < -c₀ + ∑ k, ⟪-a k, p.2 (r k)⟫_ℝ} by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, hneg, lt_abs]]
  refine (measure_union_le _ _).trans ((add_le_add (side a c₀ hm hV)
    (side (fun k => -a k) (-c₀) hmneg hVneg)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end KPZ.SampledPath
