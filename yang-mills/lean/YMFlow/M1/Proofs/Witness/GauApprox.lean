module

public import YMFlow.M1.Proofs.Witness.GauAvg
public import YMFlow.M1.Proofs.Witness.Abstract

/-!
# Witness: gauge averaging does not increase the `L¹` distance; the gauge invariant approximation
(note:2067)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Witness

open MeasureTheory YMFlow YMFlow.InfVol

variable {N : ℕ}

theorem avg_L1 (hL : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) {Y₀ : Finset (Link ℤ)}
    {φ H : (↥Y₀ → SU N) → ℝ} (hφ : Continuous φ) {C : ℝ} (hφb : ∀ u, |φ u| ≤ C)
    (hm : Measurable H) {B : ℝ} (hHb : ∀ u, |H u| ≤ B) (hg : GaugeInvY Y₀ H) :
    ∫ u, |avg Y₀ φ u - H u| ∂haarY N Y₀ ≤ ∫ u, |φ u - H u| ∂haarY N Y₀ := by
  have hψm : Measurable fun u => |φ u - H u| := (hφ.measurable.sub hm).abs
  have hcg : ∀ u, Continuous fun g : ↥(pts Y₀) → SU N => gA Y₀ g u := fun u =>
    (continuous_gA Y₀).comp (continuous_id.prodMk continuous_const)
  have hFm : Measurable (Function.uncurry fun (u : ↥Y₀ → SU N) (g : ↥(pts Y₀) → SU N) =>
      |φ (gA Y₀ g u) - H (gA Y₀ g u)|) :=
    hψm.comp ((continuous_gA Y₀).comp continuous_swap).measurable
  have hFint : Integrable (Function.uncurry fun (u : ↥Y₀ → SU N) (g : ↥(pts Y₀) → SU N) =>
      |φ (gA Y₀ g u) - H (gA Y₀ g u)|) ((haarY N Y₀).prod (haarG N Y₀)) :=
    Integrable.of_bound hFm.aestronglyMeasurable (C + B) (Filter.Eventually.of_forall fun x => by
      simp only [Function.uncurry, Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hφb _) (hHb _)))
  -- the pointwise estimate
  have hA : ∀ u, |avg Y₀ φ u - H u| ≤
      ∫ g, |φ (gA Y₀ g u) - H (gA Y₀ g u)| ∂haarG N Y₀ := by
    intro u
    have i1 : Integrable (fun g : ↥(pts Y₀) → SU N => φ (gA Y₀ g u)) (haarG N Y₀) :=
      integrable_of_abs_le (hφ.comp (hcg u)).measurable C fun g => hφb _
    have i2 : Integrable (fun g : ↥(pts Y₀) → SU N => H (gA Y₀ g u)) (haarG N Y₀) :=
      integrable_of_abs_le (hm.comp (hcg u).measurable) B fun g => hHb _
    have e : avg Y₀ φ u - H u = ∫ g, (φ (gA Y₀ g u) - H (gA Y₀ g u)) ∂haarG N Y₀ := by
      rw [integral_sub i1 i2]
      simp only [gA_inv hg, integral_const, probReal_univ, one_smul]
      rfl
    rw [e]
    exact abs_integral_le_integral_abs
  have hav : ∀ u, |avg Y₀ φ u| ≤ C := fun u => by
    calc |avg Y₀ φ u| ≤ ∫ g, |φ (gA Y₀ g u)| ∂haarG N Y₀ := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂haarG N Y₀ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const C) (Filter.Eventually.of_forall fun g => hφb _)
      _ = C := by simp
  have hlhs : Integrable (fun u => |avg Y₀ φ u - H u|) (haarY N Y₀) :=
    integrable_of_abs_le ((continuous_avg hφ).measurable.sub hm).abs (C + B) fun u => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hav _) (hHb _))
  calc ∫ u, |avg Y₀ φ u - H u| ∂haarY N Y₀
      ≤ ∫ u, ∫ g, |φ (gA Y₀ g u) - H (gA Y₀ g u)| ∂haarG N Y₀ ∂haarY N Y₀ :=
        integral_mono hlhs hFint.integral_prod_left hA
    _ = ∫ g, ∫ u, |φ (gA Y₀ g u) - H (gA Y₀ g u)| ∂haarY N Y₀ ∂haarG N Y₀ :=
        integral_integral_swap hFint
    _ = ∫ g, ∫ u, |φ u - H u| ∂haarY N Y₀ ∂haarG N Y₀ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        have := integral_map (μ := haarY N Y₀) (measurable_gA Y₀ g).aemeasurable
          (f := fun u => |φ u - H u|) hψm.aestronglyMeasurable
        rw [map_gA hL hR Y₀ g] at this
        exact this.symm
    _ = ∫ u, |φ u - H u| ∂haarY N Y₀ := by simp

theorem clamp_abs_le (x y : ℝ) (hy : 0 ≤ y ∧ y ≤ 2) : |max (min x 2) 0 - y| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_le_abs (x - y)
  have h3 := abs_nonneg (x - y)
  refine abs_le.2 ?_
  rcases le_total x 0 with h0 | h0
  · have : max (min x 2) 0 = 0 := by
      rw [min_eq_left (h0.trans (by norm_num)), max_eq_right h0]
    rw [this]; constructor <;> linarith [hy.1, hy.2]
  rcases le_total x 2 with h4 | h4
  · rw [min_eq_left h4, max_eq_left h0]; constructor <;> linarith
  · rw [min_eq_right h4, max_eq_left (by norm_num)]; constructor <;> linarith [hy.1, hy.2]

theorem exists_gauge_approx (hL : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hR : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) {Y₀ : Finset (Link ℤ)}
    {H : (↥Y₀ → SU N) → ℝ} (hm : Measurable H) (hb : ∀ u, 0 ≤ H u ∧ H u ≤ 2)
    (hg : GaugeInvY Y₀ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Hh : (↥Y₀ → SU N) → ℝ, Continuous Hh ∧ GaugeInvY Y₀ Hh ∧ (∀ u, 0 ≤ Hh u ∧ Hh u ≤ 2) ∧
      ∫ u, |Hh u - H u| ∂haarY N Y₀ ≤ δ := by
  have hHb : ∀ u, |H u| ≤ 2 := fun u => by rw [abs_of_nonneg (hb u).1]; exact (hb u).2
  have hint : Integrable H (haarY N Y₀) := integrable_of_abs_le hm 2 hHb
  obtain ⟨φ, hφ, -⟩ := hint.exists_boundedContinuous_integral_sub_le hδ
  have hφc : Continuous φ := φ.continuous
  have hφb : ∀ u, |φ u| ≤ ‖φ‖ := fun u => by
    simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm u
  have hav : ∀ u, |avg Y₀ φ u| ≤ ‖φ‖ := fun u => by
    calc |avg Y₀ φ u| ≤ ∫ g, |φ (gA Y₀ g u)| ∂haarG N Y₀ := abs_integral_le_integral_abs
      _ ≤ ∫ _, ‖φ‖ ∂haarG N Y₀ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun g => hφb _)
      _ = ‖φ‖ := by simp
  have hcont : Continuous (avg Y₀ φ) := continuous_avg hφc
  refine ⟨fun u => max (min (avg Y₀ φ u) 2) 0, ?_, ?_, fun u => ⟨le_max_right _ _, ?_⟩, ?_⟩
  · exact (hcont.min continuous_const).max continuous_const
  · intro g u
    simp only [gaugeY_eq_gA, avg_gA hR hφc]
  · exact max_le (min_le_right _ _) (by norm_num)
  · have h1 : ∫ u, |max (min (avg Y₀ φ u) 2) 0 - H u| ∂haarY N Y₀ ≤
        ∫ u, |avg Y₀ φ u - H u| ∂haarY N Y₀ := by
      refine integral_mono ?_ ?_ fun u => clamp_abs_le _ _ (hb u)
      · refine integrable_of_abs_le (((hcont.min continuous_const).max continuous_const).measurable.sub
          hm).abs 4 fun u => ?_
        rw [abs_abs]
        have := hb u
        have h2 : 0 ≤ max (min (avg Y₀ φ u) 2) 0 := le_max_right _ _
        have h3 : max (min (avg Y₀ φ u) 2) 0 ≤ 2 := max_le (min_le_right _ _) (by norm_num)
        rw [abs_le]; constructor <;> linarith
      · exact integrable_of_abs_le ((hcont.measurable.sub hm).abs) (‖φ‖ + 2) fun u => by
          rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hav _) (hHb _))
    have h2 := avg_L1 hL hR hφc hφb hm hHb hg
    have h3 : ∫ u, |φ u - H u| ∂haarY N Y₀ = ∫ x, ‖H x - φ x‖ ∂haarY N Y₀ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [Real.norm_eq_abs]
      exact abs_sub_comm _ _
    linarith

end YMFlow.M1.Witness
