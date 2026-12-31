module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Norm bounds for averages on a product measure
P2:L2570–2586. Tonelli and the probability-measure exponent comparison.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.EuclidPair

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Averaging over a probability space preserves a uniform section Lp bound.
The measures need only be sigma-finite on the unaveraged space. -/
theorem average_memLp {μ : Measure A} [SigmaFinite μ] {ν : Measure B}
    [IsProbabilityMeasure ν] {p : ℝ≥0} (hp : 1 ≤ p)
    {F : A × B → E} (hF : StronglyMeasurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᵐ b ∂ν, eLpNorm (fun a => F (a,b)) (p : ℝ≥0∞) μ ≤ C) :
    MemLp (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ∧
      eLpNorm (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ≤ C := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hp)
  have hpne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hp))
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hpow (f : A → E) (hf : AEStronglyMeasurable f μ) :
      ∫⁻ a, ‖f a‖ₑ ^ (p : ℝ) ∂μ = eLpNorm f (p : ℝ≥0∞) μ ^ (p : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.coe_ne_top hf,
      ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
  have hmeas := hF.integral_prod_right' (ν := ν)
  have heach (a : A) : ‖∫ b, F (a,b) ∂ν‖ₑ ^ (p : ℝ) ≤
      ∫⁻ b, ‖F (a,b)‖ₑ ^ (p : ℝ) ∂ν := by
    have hm : AEStronglyMeasurable (fun b => F (a,b)) ν :=
      (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have h1 : ‖∫ b, F (a,b) ∂ν‖ₑ ≤ eLpNorm (fun b => F (a,b)) (p : ℝ≥0∞) ν := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm hm]
      exact eLpNorm_le_eLpNorm_of_exponent_le hp'
    refine (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.coe_ne_top hm,
      ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
  have hbound : ∫⁻ a, ‖∫ b, F (a,b) ∂ν‖ₑ ^ (p : ℝ) ∂μ ≤ C ^ (p : ℝ) := by
    calc
      _ ≤ ∫⁻ a, ∫⁻ b, ‖F (a,b)‖ₑ ^ (p : ℝ) ∂ν ∂μ := lintegral_mono heach
      _ = ∫⁻ b, ∫⁻ a, ‖F (a,b)‖ₑ ^ (p : ℝ) ∂μ ∂ν :=
        lintegral_lintegral_swap (hF.enorm.pow_const _).aemeasurable
      _ ≤ ∫⁻ _, C ^ (p : ℝ) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [h] with b hb
        rw [hpow (fun a => F (a,b))
          (hF.comp_measurable measurable_prodMk_right).aestronglyMeasurable]
        exact ENNReal.rpow_le_rpow hb hp0.le
      _ = _ := by simp
  have hnorm : eLpNorm (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ≤ C := by
    rw [← ENNReal.rpow_le_rpow_iff hp0, ← hpow _ hmeas.aestronglyMeasurable]
    exact hbound
  refine ⟨?_, hnorm⟩
  exact hnorm.trans_lt hC.lt_top

/-- Integral Minkowski in nonnegative form, when the left moment is finite. -/
theorem lintegral_minkowski_of_finite {μ : Measure A} [SigmaFinite μ]
    {ν : Measure B} [SigmaFinite ν] {p : ℝ} (hp : 1 < p)
    {g : A → ℝ≥0∞} {F : A × B → ℝ≥0∞}
    (hg : Measurable g) (hF : Measurable F)
    (hfin : (∫⁻ a, g a ^ p ∂μ) ≠ ∞)
    (h : ∀ᵐ a ∂μ, g a ≤ ∫⁻ b, F (a,b) ∂ν) :
    (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ b, (∫⁻ a, F (a,b) ^ p ∂μ) ^ (1 / p) ∂ν := by
  let q : ℝ := p / (p - 1)
  let S := ∫⁻ a, g a ^ p ∂μ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : p.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · exact hp
    · dsimp [q]
      field_simp
      ring
  have hq0 : 0 < q := hq.symm.pos
  have hrec : 1 / p + 1 / q = 1 := by simpa [one_div] using hq.inv_add_inv_eq_one
  have hm (a : A) : g a ^ p = g a ^ (p - 1) * g a := by
    calc
      _ = g a ^ ((p - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp.le)
        zero_le_one, ENNReal.rpow_one]
  have hs : S ≤ S ^ (1 / q) *
      ∫⁻ b, (∫⁻ a, F (a,b) ^ p ∂μ) ^ (1 / p) ∂ν := by
    calc
      S ≤ ∫⁻ a, g a ^ (p - 1) * ∫⁻ b, F (a,b) ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [h] with a ha
        rw [hm]
        exact mul_le_mul_right ha _
      _ = ∫⁻ a, ∫⁻ b, g a ^ (p - 1) * F (a,b) ∂ν ∂μ := by
        apply lintegral_congr
        intro a
        exact (lintegral_const_mul _ (show Measurable (fun b => F (a,b)) from
          hF.comp measurable_prodMk_left)).symm
      _ = ∫⁻ b, ∫⁻ a, g a ^ (p - 1) * F (a,b) ∂μ ∂ν := by
        apply lintegral_lintegral_swap
        exact (((hg.comp measurable_fst).pow_const _).mul hF).aemeasurable
      _ ≤ ∫⁻ b, S ^ (1 / q) * (∫⁻ a, F (a,b) ^ p ∂μ) ^ (1 / p) ∂ν := by
        apply lintegral_mono
        intro b
        have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq.symm
          (f := fun a => g a ^ (p - 1))
          (g := fun a => F (a,b))
          (hg.pow_const _).aemeasurable (hF.comp measurable_prodMk_right).aemeasurable
        simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at H
        have hmul : (p - 1) * q = p := by dsimp [q]; field_simp [ne_of_gt (sub_pos.mpr hp)]
        rw [hmul] at H
        exact H
      _ = _ := by
        have hm' : Measurable (fun b => (∫⁻ a, F (a,b) ^ p ∂μ) ^ (1 / p)) :=
          ((hF.pow_const p).lintegral_prod_left' (μ := μ)).pow_const _
        exact lintegral_const_mul _ hm'
  by_cases hzero : S = 0
  · change S ^ (1 / p) ≤ _
    rw [hzero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hsplit : S = S ^ (1 / q) * S ^ (1 / p) := by
    rw [← ENNReal.rpow_add _ _ hzero hfin, add_comm, hrec, ENNReal.rpow_one]
  change S ^ (1 / p) ≤ _
  nth_rw 1 [hsplit] at hs
  -- Cancel the finite, nonzero power of S.
  exact (ENNReal.mul_le_mul_iff_right
    ((ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hzero) (by positivity)).ne')
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)).mp hs

/-- Integral Minkowski for a measurable nonnegative majorant on a finite
measure space, without an a priori moment assumption on the function. -/
theorem lintegral_minkowski {μ : Measure A} [IsFiniteMeasure μ]
    {ν : Measure B} [SigmaFinite ν] {p : ℝ} (hp : 1 < p)
    {g : A → ℝ≥0∞} {F : A × B → ℝ≥0∞}
    (hg : Measurable g) (hF : Measurable F)
    (h : ∀ᵐ a ∂μ, g a ≤ ∫⁻ b, F (a,b) ∂ν) :
    (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ b, (∫⁻ a, F (a,b) ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let G (n : ℕ) (a : A) := min (g a ^ p) (n : ℝ≥0∞)
  let T := ∫⁻ b, (∫⁻ a, F (a,b) ^ p ∂μ) ^ (1 / p) ∂ν
  have hG (n : ℕ) : Measurable (G n) := (hg.pow_const _).min measurable_const
  have hfin (n : ℕ) : (∫⁻ a, G n a ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ : A, (n : ℝ≥0∞) ∂μ := lintegral_mono fun _ => min_le_right _ _
      _ < ∞ := by simpa using ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top μ _)
  have hstep (n : ℕ) : ∫⁻ a, G n a ∂μ ≤ T ^ p := by
    let gn := fun a => G n a ^ (1 / p)
    have hpow : ∀ a, gn a ^ p = G n a := by
      intro a
      dsimp [gn]
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    have hgn : ∀ a, gn a ≤ g a := by
      intro a
      rw [← ENNReal.rpow_le_rpow_iff hp0, hpow]
      exact min_le_left _ _
    have hh := lintegral_minkowski_of_finite hp
      ((hG n).pow_const (1 / p)) hF
      (g := gn) (by simpa only [hpow] using hfin n)
      (h.mono fun a ha => (hgn a).trans ha)
    rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp0), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    simpa only [hpow] using hh
  have hm : (fun a => g a ^ p) = fun a => ⨆ n : ℕ, G n a := by
    funext a
    change g a ^ p = ⨆ n : ℕ, g a ^ p ⊓ (n : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, hm,
    lintegral_iSup hG (fun n m hnm a => min_le_min_left _ (by exact_mod_cast hnm))]
  simpa only [T, one_div] using iSup_le hstep

omit [NormedSpace ℝ E] in
/-- Norm estimate from a pointwise integral majorant, including finiteness of the
resulting Lp norm. -/
theorem memLp_of_lintegral_bound {μ : Measure A} [IsFiniteMeasure μ]
    {ν : Measure B} [SigmaFinite ν] {p : ℝ≥0} (hp : 1 < p)
    {f : A → E} (hf : StronglyMeasurable f) {F : A × B → ℝ≥0∞} (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᵐ a ∂μ, ‖f a‖ₑ ≤ ∫⁻ b, F (a,b) ∂ν)
    (hbound : (∫⁻ b, (∫⁻ a, F (a,b) ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) ∂ν) ≤ C) :
    MemLp f (p : ℝ≥0∞) μ ∧ eLpNorm f (p : ℝ≥0∞) μ ≤ C := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans hp))
  have hk := lintegral_minkowski (by exact_mod_cast hp : (1 : ℝ) < p) hf.enorm hF h
  have hl : eLpNorm f (p : ℝ≥0∞) μ ≤ C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.coe_ne_top
      hf.aestronglyMeasurable, ENNReal.coe_toReal]
    exact hk.trans hbound
  exact ⟨hl.trans_lt hC.lt_top, hl⟩

/-- Minkowski for a Bochner integral with an integrable real majorant for the
section Lp norms. No a priori integrability of the joint sections is needed. -/
theorem integral_lpNorm_le {μ : Measure A} [IsFiniteMeasure μ]
    {ν : Measure B} [SigmaFinite ν] {p : ℝ≥0} (hp : 1 < p)
    {F : A × B → E} (hF : StronglyMeasurable F) {g : B → ℝ}
    (hg : Integrable g ν) (hg0 : ∀ᵐ b ∂ν, 0 ≤ g b)
    (h : ∀ᵐ b ∂ν, MemLp (fun a => F (a,b)) (p : ℝ≥0∞) μ ∧
      lpNorm (fun a => F (a,b)) (p : ℝ≥0∞) μ ≤ g b) :
    MemLp (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ∧
      lpNorm (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ≤ ∫ b, g b ∂ν := by
  have hpne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans hp))
  have hb : (∫⁻ b, (∫⁻ a, ‖F (a,b)‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) ∂ν) ≤
      ENNReal.ofReal (∫ b, g b ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg hg0]
    apply lintegral_mono_ae
    filter_upwards [h] with b hb
    have hm := hb.1.aestronglyMeasurable
    rw [← ENNReal.coe_toReal (r := (p : ℝ≥0)), ← eLpNorm_eq_lintegral_rpow_enorm_toReal
      hpne ENNReal.coe_ne_top hm]
    rw [← ofReal_lpNorm hb.1]
    exact ENNReal.ofReal_le_ofReal hb.2
  obtain ⟨hm,hn⟩ := memLp_of_lintegral_bound hp
    (hF.integral_prod_right' (ν := ν)) hF.enorm ENNReal.ofReal_ne_top
    (.of_forall fun a => enorm_integral_le_lintegral_enorm _) hb
  exact ⟨hm, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg_of_ae hg0))⟩

/-- Integrating out an independent probability variable is contractive in Lp
of the product. -/
theorem product_average_lp {μ : Measure A} [SigmaFinite μ] {ν : Measure B}
    [IsProbabilityMeasure ν] {p : ℝ≥0} (hp : 1 ≤ p)
    {F : A × B → E} (hF : StronglyMeasurable F) (h : MemLp F (p : ℝ≥0∞) (μ.prod ν)) :
    MemLp (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ∧
      lpNorm (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ≤
        lpNorm F (p : ℝ≥0∞) (μ.prod ν) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hp)
  have hpne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hp))
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hmeas := hF.integral_prod_right' (ν := ν)
  have heach (a : A) : ‖∫ b, F (a,b) ∂ν‖ₑ ^ (p : ℝ) ≤
      ∫⁻ b, ‖F (a,b)‖ₑ ^ (p : ℝ) ∂ν := by
    have hm : AEStronglyMeasurable (fun b => F (a,b)) ν :=
      (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have h1 : ‖∫ b, F (a,b) ∂ν‖ₑ ≤ eLpNorm (fun b => F (a,b)) (p : ℝ≥0∞) ν := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm hm]
      exact eLpNorm_le_eLpNorm_of_exponent_le hp'
    refine (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.coe_ne_top hm,
      ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
  have hn : eLpNorm (fun a => ∫ b, F (a,b) ∂ν) (p : ℝ≥0∞) μ ≤
      eLpNorm F (p : ℝ≥0∞) (μ.prod ν) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.coe_ne_top
      hmeas.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_enorm_toReal hpne
      ENNReal.coe_ne_top hF.aestronglyMeasurable, ENNReal.coe_toReal,
      lintegral_prod _ (hF.enorm.pow_const (p : ℝ)).aemeasurable]
    exact ENNReal.rpow_le_rpow (lintegral_mono heach) (by positivity)
  exact ⟨hn.trans_lt h.eLpNorm_lt_top, ENNReal.toReal_mono h.eLpNorm_ne_top hn⟩

end SigmaModel.EuclidPair
