module

public import Phi44.Defs.S9.FiniteVolume
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness and polynomial tests for the exponential estimates of Lemma 9.1. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44.Proofs.Moment

/-- The nonnegative test in the exponential moment bound. -/
@[expose] noncomputable def squareWeight (V : Finset Site) (φ : Field) : ℝ :=
  Real.exp (∑ y ∈ V, φ y ^ 2)

theorem squareWeight_continuous (V : Finset Site) : Continuous (squareWeight V) :=
  Real.continuous_exp.comp (continuous_finsetSum _ fun y _ => (continuous_apply y).pow 2)

theorem measure_squareTail_le {α : Type} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) {B t : ℝ}
    (hB : ∫⁻ z, ENNReal.ofReal (Real.exp (f z)) ∂μ ≤ ENNReal.ofReal (Real.exp B)) :
    μ {z | t ≤ f z} ≤ ENNReal.ofReal (Real.exp (B - t)) := by
  have he (z : α) : ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (f z)) ↔ t ≤ f z := by
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]
  have hs : {z | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (f z))} =
      {z | t ≤ f z} := Set.ext he
  have hh := meas_ge_le_lintegral_div (μ := μ) ((Real.measurable_exp.comp hf).ennreal_ofReal.aemeasurable)
    ((ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne') ENNReal.ofReal_ne_top
  simp only [Function.comp_apply] at hh
  rw [hs] at hh
  have hd := mul_le_mul' hB (le_refl (ENNReal.ofReal (Real.exp t))⁻¹)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hd
  refine hh.trans (hd.trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos t), Real.exp_sub]

private theorem coordinate_tail (P : ℕ → ProbabilityMeasure Field) (x : Site) {B : ℝ} {ε : ℝ≥0∞}
    (hε : 0 < ε) (h : ∀ᶠ n in atTop,
      ∫⁻ φ, ENNReal.ofReal (squareWeight {x} φ) ∂(P n : Measure Field) ≤
        ENNReal.ofReal (Real.exp B)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, (P n : Measure Field) {φ | R < |φ x|} ≤ ε := by
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (B - r))) atTop (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ => B - r) atTop atBot := by
      simpa only [sub_eq_add_neg, add_comm B] using
        tendsto_atBot_add_const_right (f := fun r : ℝ => -r) _ B tendsto_neg_atTop_atBot
    have h0 := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hb)
    simpa only [ENNReal.ofReal_zero, Function.comp_apply] using h0
  obtain ⟨r, hr⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 ε hε)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  have htail (n : ℕ) (hn : n₀ ≤ n) :
      (P n : Measure Field) {φ | max 1 r < |φ x|} ≤ ε := by
    have hh := hn₀ n hn
    simp only [squareWeight, Finset.sum_singleton] at hh
    refine (measure_mono (t := {φ : Field | max 1 r ≤ φ x ^ 2}) ?_).trans
      ((measure_squareTail_le _ ((measurable_pi_apply x).pow_const 2) hh).trans (hr _ (le_max_right _ _)).le)
    intro φ hφ
    change max 1 r < |φ x| at hφ
    change max 1 r ≤ φ x ^ 2
    have h1 : 1 ≤ |φ x| := (le_max_left 1 r).trans hφ.le
    have hs := mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ x))
    rw [one_mul, ← pow_two, sq_abs] at hs
    exact hφ.le.trans hs
  have hinitial (i : Fin n₀) : ∃ R : ℝ, ∀ φ : Field, R < |φ x| →
      φ ∈ (Classical.choose
        ((isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
          (isTightMeasureSet_singleton (μ := (P i : Measure Field)))) ε hε))ᶜ := by
    let K := Classical.choose ((isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (P i : Measure Field)))) ε hε)
    have hK : IsCompact K := (Classical.choose_spec ((isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (P i : Measure Field)))) ε hε)).1
    obtain ⟨R, hR⟩ := hK.bddAbove_image ((continuous_apply x).abs.continuousOn)
    exact ⟨R, fun φ hφ hk => not_lt_of_ge (hR ⟨φ, hk, rfl⟩) hφ⟩
  choose R hR using hinitial
  let R' := max 1 r + ∑ i, max 0 (R i)
  have hsum : 0 ≤ ∑ i, max 0 (R i) := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hR' : max 1 r ≤ R' := le_add_of_nonneg_right hsum
  refine ⟨R', (zero_le_one.trans (le_max_left _ _)).trans hR', fun n => ?_⟩
  by_cases hn : n₀ ≤ n
  · exact (measure_mono fun φ hφ => hR'.trans_lt hφ).trans (htail n hn)
  · let i : Fin n₀ := ⟨n, Nat.lt_of_not_ge hn⟩
    have hr' : R i ≤ R' := (le_max_right _ _).trans
      ((Finset.single_le_sum (f := fun j => max 0 (R j)) (fun _ _ => le_max_left _ _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _))))
    exact (measure_mono fun φ hφ => hR i φ (hr'.trans_lt hφ)).trans
      ((Classical.choose_spec ((isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (P i : Measure Field)))) ε hε)).2 _ rfl)

theorem probability_subsequence (P : ℕ → ProbabilityMeasure Field) (B : ℝ)
    (h : ∀ x : Site, ∀ᶠ n in atTop,
      ∫⁻ φ, ENNReal.ofReal (squareWeight {x} φ) ∂(P n : Measure Field) ≤
        ENNReal.ofReal (Real.exp B)) :
    ∃ (s : ℕ → ℕ) (γ : ProbabilityMeasure Field), StrictMono s ∧ Tendsto (P ∘ s) atTop (𝓝 γ) := by
  have hT : IsTightMeasureSet {(p : Measure Field) | ∃ q ∈ Set.range P, (q : Measure Field) = p} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' Site
    choose R _ hR using fun x => coordinate_tail P x (hδ x) (h x)
    let K : Set Field := Set.pi Set.univ (fun x => Set.Icc (-R x) (R x))
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Kᶜ ⊆ ⋃ x : Site, {φ : Field | R x < |φ x|} := by
      intro φ hφ
      simp only [K, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
        ← abs_le, not_forall, not_le] at hφ
      exact Set.mem_iUnion.mpr hφ
    refine ⟨K, hK, fun μ ⟨q, ⟨n, hn⟩, hq⟩ => ?_⟩
    rw [← hq, ← hn]
    exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum (fun x => hR x n)).trans hsum.le))
  have hc : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨γ, _, s, hs, hlim⟩ := hc.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  exact ⟨s, γ, hs, hlim⟩

theorem limit_exp_bound {P : ℕ → ProbabilityMeasure Field} {γ : ProbabilityMeasure Field}
    (hlim : Tendsto P atTop (𝓝 γ)) (V : Finset Site) (B : ℕ → ℝ) {b : ℝ}
    (hB : Tendsto B atTop (𝓝 b))
    (h : ∀ᶠ n in atTop, ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂(P n : Measure Field) ≤
      ENNReal.ofReal (Real.exp (B n))) :
    ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂(γ : Measure Field) ≤
      ENNReal.ofReal (Real.exp b) := by
  have hh := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (squareWeight_continuous V) (fun φ => (Real.exp_pos _).le)
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)
  refine hh.trans ((Filter.liminf_le_liminf h).trans_eq ?_)
  exact (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp hB)).liminf_eq

end Phi44.Proofs.Moment
