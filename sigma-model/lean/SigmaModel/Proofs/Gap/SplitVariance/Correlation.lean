module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SigmaModel.Proofs.Prob.Schur.CovarianceSchur

/-!
# Weak influence gives weak correlation, for `GapSplitVariance`, P2:L6117–6131

A law on a product with a density `r`, bounded above and below, relative to a product of
probability laws. If any two normalised rows of `r`, and any two normalised columns, are within
`δ` in `L¹`, then centred functions of the two coordinates have correlation at most `δ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapSplitVariance

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (m₁ : Measure α) [IsProbabilityMeasure m₁] (m₂ : Measure β) [IsProbabilityMeasure m₂]

private lemma integrable_of_abs_le {γ : Type*} [MeasurableSpace γ] (μ : Measure γ)
    [IsFiniteMeasure μ] {f : γ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound (C := C) hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using h x)

private lemma integral_mem_Icc {γ : Type*} [MeasurableSpace γ] (μ : Measure γ)
    [IsProbabilityMeasure μ] {f : γ → ℝ} (hf : Measurable f) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (h : ∀ x, lo ≤ f x ∧ f x ≤ hi) : lo ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ hi := by
  have hi' : Integrable f μ := integrable_of_abs_le μ hf hi fun x => by
    rw [abs_of_nonneg (hlo.trans (h x).1)]
    exact (h x).2
  constructor
  · simpa using integral_mono (integrable_const lo) hi' fun x => (h x).1
  · simpa using integral_mono hi' (integrable_const hi) fun x => (h x).2

/-- Normalised rows which are within `δ` of each other in `L¹` are within `δ` of the density of
the second marginal, which is their mixture. -/
private lemma fibre_L1 (r : α × β → ℝ) (hr : Measurable r) {lo hi : ℝ} (hlo : 0 < lo)
    (hb : ∀ z, lo ≤ r z ∧ r z ≤ hi) (h1 : (∫ a, ∫ b, r (a, b) ∂m₂ ∂m₁) = 1) {δ : ℝ}
    (hrow : ∀ a a', (∫ b, |r (a, b) / (∫ y, r (a, y) ∂m₂) -
      r (a', b) / (∫ y, r (a', y) ∂m₂)| ∂m₂) ≤ δ) (a : α) :
    (∫ b, |r (a, b) / (∫ y, r (a, y) ∂m₂) - ∫ x, r (x, b) ∂m₁| ∂m₂) ≤ δ := by
  set r₁ : α → ℝ := fun x => ∫ y, r (x, y) ∂m₂ with hr₁
  set k : α → β → ℝ := fun x y => r (x, y) / r₁ x with hk
  change (∫ b, |k a b - ∫ x, r (x, b) ∂m₁| ∂m₂) ≤ δ
  have hr₁m : Measurable r₁ := hr.stronglyMeasurable.integral_prod_right'.measurable
  have hr₁b : ∀ x, lo ≤ r₁ x ∧ r₁ x ≤ hi := fun x =>
    integral_mem_Icc m₂ (hr.comp measurable_prodMk_left) hlo.le fun _ => hb _
  have hr₁0 : ∀ x, 0 < r₁ x := fun x => hlo.trans_le (hr₁b x).1
  have hhi : 0 ≤ hi := (hr₁0 a).le.trans (hr₁b a).2
  have hr0 : ∀ z, 0 ≤ r z := fun z => hlo.le.trans (hb z).1
  have hkb : ∀ x y, 0 ≤ k x y ∧ k x y ≤ hi / lo := fun x y =>
    ⟨div_nonneg (hr0 _) (hr₁0 x).le, div_le_div₀ hhi (hb _).2 hlo (hr₁b x).1⟩
  have hkm : Measurable fun p : α × β => k p.1 p.2 := hr.div (hr₁m.comp measurable_fst)
  let G : α × β → ℝ := fun p => r₁ p.1 * |k a p.2 - k p.1 p.2|
  have hGm : Measurable G :=
    (hr₁m.comp measurable_fst).mul
      (((hkm.comp measurable_prodMk_left).comp measurable_snd).sub hkm).abs
  have hGb : ∀ p, |G p| ≤ hi * (hi / lo) := by
    intro p
    rw [abs_of_nonneg (mul_nonneg (hr₁0 _).le (abs_nonneg _))]
    refine mul_le_mul (hr₁b _).2 ?_ (abs_nonneg _) hhi
    exact abs_sub_le_of_nonneg_of_le (hkb _ _).1 (hkb _ _).2 (hkb _ _).1 (hkb _ _).2
  have hG : Integrable G (m₁.prod m₂) := integrable_of_abs_le _ hGm _ hGb
  have hr₁i : Integrable r₁ m₁ := integrable_of_abs_le _ hr₁m hi fun x => by
    rw [abs_of_nonneg (hr₁0 x).le]
    exact (hr₁b x).2
  have hmix : ∀ b, |k a b - ∫ x, r (x, b) ∂m₁| ≤ ∫ x, G (x, b) ∂m₁ := by
    intro b
    have hrb : Integrable (fun x => r (x, b)) m₁ :=
      integrable_of_abs_le _ (hr.comp measurable_prodMk_right) hi fun x => by
        rw [abs_of_nonneg (hr0 _)]
        exact (hb _).2
    have heq : k a b - (∫ x, r (x, b) ∂m₁) = ∫ x, (r₁ x * k a b - r (x, b)) ∂m₁ := by
      have h1' : (∫ x, r₁ x ∂m₁) = 1 := h1
      rw [integral_sub (hr₁i.mul_const _) hrb, integral_mul_const, h1', one_mul]
    rw [heq]
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
    have hx : r (x, b) = r₁ x * k x b := (mul_div_cancel₀ _ (hr₁0 x).ne').symm
    change |r₁ x * k a b - r (x, b)| = r₁ x * |k a b - k x b|
    rw [hx, ← mul_sub, abs_mul, abs_of_nonneg (hr₁0 x).le]
  have hka : Integrable (fun y => k a y) m₂ := by
    have hm : Measurable fun y => k a y := hkm.comp (measurable_prodMk_left (x := a))
    refine integrable_of_abs_le m₂ hm (hi / lo) fun y => ?_
    rw [abs_of_nonneg (hkb a y).1]
    exact (hkb a y).2
  have hr₂i : Integrable (fun y => ∫ x, r (x, y) ∂m₁) m₂ := by
    have hm : Measurable fun y => ∫ x, r (x, y) ∂m₁ :=
      hr.stronglyMeasurable.integral_prod_left'.measurable
    refine integrable_of_abs_le m₂ hm hi fun y => ?_
    have h : lo ≤ ∫ x, r (x, y) ∂m₁ ∧ (∫ x, r (x, y) ∂m₁) ≤ hi :=
      integral_mem_Icc m₁ (f := fun x => r (x, y)) (hr.comp measurable_prodMk_right) hlo.le
        fun _ => hb _
    rw [abs_of_nonneg (hlo.le.trans h.1)]
    exact h.2
  have hleft : Integrable (fun b => |k a b - ∫ x, r (x, b) ∂m₁|) m₂ := (hka.sub hr₂i).abs
  calc (∫ b, |k a b - ∫ x, r (x, b) ∂m₁| ∂m₂)
      ≤ ∫ b, ∫ x, G (x, b) ∂m₁ ∂m₂ := integral_mono hleft hG.integral_prod_right hmix
    _ = ∫ x, ∫ b, G (x, b) ∂m₂ ∂m₁ :=
        (integral_integral_swap (f := fun x b => G (x, b)) hG).symm
    _ ≤ ∫ x, r₁ x * δ ∂m₁ := by
        refine integral_mono hG.integral_prod_left (hr₁i.mul_const _) fun x => ?_
        change (∫ b, r₁ x * |k a b - k x b| ∂m₂) ≤ r₁ x * δ
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hrow a x) (hr₁0 x).le
    _ = δ := by
        have h1' : (∫ x, r₁ x ∂m₁) = 1 := h1
        rw [integral_mul_const, h1', one_mul]

private lemma fst_withDensity (r : α × β → ℝ) (hr : Measurable r) {hi : ℝ}
    (hb : ∀ z, 0 ≤ r z ∧ r z ≤ hi) :
    ((m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)).fst =
      m₁.withDensity fun a => ENNReal.ofReal (∫ b, r (a, b) ∂m₂) := by
  ext E hE
  have hset : Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set β) := Set.prod_univ.symm
  rw [Measure.fst_apply hE, withDensity_apply _ (measurable_fst hE), withDensity_apply _ hE,
    hset, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hr.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun a => ?_
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun b => (hb _).1)).symm
  exact integrable_of_abs_le _ (hr.comp measurable_prodMk_left) hi fun b => by
    rw [abs_of_nonneg (hb _).1]
    exact (hb _).2

private lemma snd_withDensity (r : α × β → ℝ) (hr : Measurable r) {hi : ℝ}
    (hb : ∀ z, 0 ≤ r z ∧ r z ≤ hi) :
    ((m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)).snd =
      m₂.withDensity fun b => ENNReal.ofReal (∫ a, r (a, b) ∂m₁) := by
  ext E hE
  have hset : Prod.snd ⁻¹' E = (Set.univ : Set α) ×ˢ E := Set.univ_prod.symm
  rw [Measure.snd_apply hE, withDensity_apply _ (measurable_snd hE), withDensity_apply _ hE,
    hset, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ hr.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun b => ?_
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun a => (hb _).1)).symm
  exact integrable_of_abs_le _ (hr.comp measurable_prodMk_right) hi fun a => by
    rw [abs_of_nonneg (hb _).1]
    exact (hb _).2

/-- Weighted Schur test of P2:L6119–6131: if the normalised rows and the normalised columns of a
bounded density are within `δ` of each other in `L¹`, functions of the two coordinates, the
first of them centred, have correlation at most `δ`. -/
theorem abs_correlation_le_of_fibre_L1 (r : α × β → ℝ) (hr : Measurable r) {lo hi : ℝ}
    (hlo : 0 < lo) (hb : ∀ z, lo ≤ r z ∧ r z ≤ hi) (h1 : (∫ z, r z ∂m₁.prod m₂) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hrow : ∀ a a', (∫ b, |r (a, b) / (∫ y, r (a, y) ∂m₂) -
      r (a', b) / (∫ y, r (a', y) ∂m₂)| ∂m₂) ≤ δ)
    (hcol : ∀ b b', (∫ a, |r (a, b) / (∫ x, r (x, b) ∂m₁) -
      r (a, b') / (∫ x, r (x, b') ∂m₁)| ∂m₁) ≤ δ)
    (U : α → ℝ) (V : β → ℝ) (hU : Measurable U) (hV : Measurable V)
    (hU2 : MemLp U 2 ((m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)).fst)
    (hV2 : MemLp V 2 ((m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)).snd)
    (hU0 : (∫ a, U a ∂((m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)).fst) = 0) :
    |∫ z, U z.1 * V z.2 ∂(m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)| ≤
      δ * Real.sqrt (∫ a, U a ^ 2 ∂((m₁.prod m₂).withDensity
          fun z => ENNReal.ofReal (r z)).fst) *
        Real.sqrt (∫ b, V b ^ 2 ∂((m₁.prod m₂).withDensity
          fun z => ENNReal.ofReal (r z)).snd) := by
  have hr0 : ∀ z, 0 ≤ r z := fun z => hlo.le.trans (hb z).1
  have hfst := fst_withDensity m₁ m₂ r hr (hi := hi) fun z => ⟨hr0 z, (hb z).2⟩
  have hsnd := snd_withDensity m₁ m₂ r hr (hi := hi) fun z => ⟨hr0 z, (hb z).2⟩
  have hri : Integrable r (m₁.prod m₂) := integrable_of_abs_le _ hr hi fun z => by
    rw [abs_of_nonneg (hr0 z)]
    exact (hb z).2
  have hprob : IsProbabilityMeasure ((m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hri (ae_of_all _ hr0), h1, ENNReal.ofReal_one]⟩
  set r₁ : α → ℝ := fun a => ∫ b, r (a, b) ∂m₂ with hr₁
  set r₂ : β → ℝ := fun b => ∫ a, r (a, b) ∂m₁ with hr₂
  have hr₁m : Measurable r₁ := hr.stronglyMeasurable.integral_prod_right'.measurable
  have hr₂m : Measurable r₂ := hr.stronglyMeasurable.integral_prod_left'.measurable
  have hr₁b : ∀ a, lo ≤ r₁ a ∧ r₁ a ≤ hi := fun a =>
    integral_mem_Icc m₂ (hr.comp measurable_prodMk_left) hlo.le fun _ => hb _
  have hr₂b : ∀ b, lo ≤ r₂ b ∧ r₂ b ≤ hi := fun b =>
    integral_mem_Icc m₁ (hr.comp measurable_prodMk_right) hlo.le fun _ => hb _
  have hr₁0 : ∀ a, 0 < r₁ a := fun a => hlo.trans_le (hr₁b a).1
  have hr₂0 : ∀ b, 0 < r₂ b := fun b => hlo.trans_le (hr₂b b).1
  set ν₁ := m₁.withDensity fun a => ENNReal.ofReal (r₁ a) with hν₁
  set ν₂ := m₂.withDensity fun b => ENNReal.ofReal (r₂ b) with hν₂
  have : IsProbabilityMeasure ν₁ := by
    rw [← hfst]
    infer_instance
  have : IsProbabilityMeasure ν₂ := by
    rw [← hsnd]
    infer_instance
  let p : α × β → ℝ := fun z => r z / (r₁ z.1 * r₂ z.2)
  have hpm : Measurable p :=
    hr.div ((hr₁m.comp measurable_fst).mul (hr₂m.comp measurable_snd))
  have hp0 : ∀ z, 0 ≤ p z := fun z =>
    div_nonneg (hr0 z) (mul_pos (hr₁0 _) (hr₂0 _)).le
  have hpb : ∀ z, |p z - 1| ≤ hi / (lo * lo) + 1 := by
    intro z
    have h : p z ≤ hi / (lo * lo) :=
      div_le_div₀ ((hr0 z).trans (hb z).2) (hb z).2 (mul_pos hlo hlo)
        (mul_le_mul (hr₁b _).1 (hr₂b _).1 hlo.le (hr₁0 _).le)
    rw [abs_le]
    constructor <;> linarith [hp0 z]
  have hlaw : ((m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)) =
      (ν₁.prod ν₂).withDensity fun z => ENNReal.ofReal (p z) := by
    rw [hν₁, hν₂, prod_withDensity hr₁m.ennreal_ofReal hr₂m.ennreal_ofReal,
      ← withDensity_mul _ (by fun_prop) hpm.ennreal_ofReal]
    refine congrArg _ (funext fun z => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hr₁0 _).le,
      ← ENNReal.ofReal_mul (mul_pos (hr₁0 _) (hr₂0 _)).le]
    exact congrArg _ (mul_div_cancel₀ _ (mul_pos (hr₁0 _) (hr₂0 _)).ne').symm
  have h1' : (∫ a, ∫ b, r (a, b) ∂m₂ ∂m₁) = 1 := (integral_prod r hri).symm.trans h1
  have h1'' : (∫ b, ∫ a, r (a, b) ∂m₁ ∂m₂) = 1 := (integral_prod_symm r hri).symm.trans h1
  have hfib₁ : ∀ a, Integrable (fun b => |p (a, b) - 1|) ν₂ ∧
      (∫ b, |p (a, b) - 1| ∂ν₂) ≤ δ := by
    intro a
    refine ⟨integrable_of_abs_le _ ((hpm.comp measurable_prodMk_left).sub_const _).abs
      (hi / (lo * lo) + 1) (fun b => by rw [abs_abs]; exact hpb _), ?_⟩
    rw [hν₂, integral_withDensity_eq_integral_toReal_smul hr₂m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun b => ?_))
      (fibre_L1 m₁ m₂ r hr hlo hb h1' hrow a)
    change (ENNReal.ofReal (r₂ b)).toReal * |p (a, b) - 1| = |r (a, b) / r₁ a - r₂ b|
    rw [ENNReal.toReal_ofReal (hr₂0 b).le]
    nth_rewrite 1 [← abs_of_pos (hr₂0 b)]
    rw [← abs_mul]
    refine congrArg _ ?_
    have := (hr₁0 a).ne'
    have := (hr₂0 b).ne'
    simp only [p]
    field_simp
  have hfib₂ : ∀ b, Integrable (fun a => |p (a, b) - 1|) ν₁ ∧
      (∫ a, |p (a, b) - 1| ∂ν₁) ≤ δ := by
    intro b
    refine ⟨integrable_of_abs_le _ ((hpm.comp measurable_prodMk_right).sub_const _).abs
      (hi / (lo * lo) + 1) (fun a => by rw [abs_abs]; exact hpb _), ?_⟩
    rw [hν₁, integral_withDensity_eq_integral_toReal_smul hr₁m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun a => ?_))
      (fibre_L1 m₂ m₁ (fun z => r z.swap) (hr.comp measurable_swap) hlo (fun z => hb _)
        h1'' hcol b)
    change (ENNReal.ofReal (r₁ a)).toReal * |p (a, b) - 1| = |r (a, b) / r₂ b - r₁ a|
    rw [ENNReal.toReal_ofReal (hr₁0 a).le]
    nth_rewrite 1 [← abs_of_pos (hr₁0 a)]
    rw [← abs_mul]
    refine congrArg _ ?_
    have := (hr₁0 a).ne'
    have := (hr₂0 b).ne'
    simp only [p]
    field_simp
  rw [hfst] at hU2 hU0 ⊢
  rw [hsnd] at hV2 ⊢
  obtain ⟨hint, hschur⟩ := ProbCovarianceSchur.proof α β ν₁ ν₂ p δ hpm hp0 hδ hfib₁ hfib₂
    U V hU hV hU2 hV2
  have hUV : Integrable (fun z : α × β => U z.1 * V z.2) (ν₁.prod ν₂) :=
    (hU2.integrable one_le_two).mul_prod (hV2.integrable one_le_two)
  have heq : (∫ z, U z.1 * V z.2 ∂(m₁.prod m₂).withDensity fun z => ENNReal.ofReal (r z)) =
      ∫ z, U z.1 * V z.2 * (p z - 1) ∂ν₁.prod ν₂ := by
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hsum : (∫ z, (ENNReal.ofReal (p z)).toReal • (U z.1 * V z.2) ∂ν₁.prod ν₂) =
        (∫ z, U z.1 * V z.2 * (p z - 1) ∂ν₁.prod ν₂) +
          ∫ z, U z.1 * V z.2 ∂ν₁.prod ν₂ := by
      rw [← integral_add hint hUV]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change (ENNReal.ofReal (p z)).toReal * (U z.1 * V z.2) = _
      rw [ENNReal.toReal_ofReal (hp0 z)]
      ring
    rw [hsum, integral_prod_mul U V, hU0, zero_mul, add_zero]
  rw [heq]
  exact hschur

end SigmaModel.GapSplitVariance
