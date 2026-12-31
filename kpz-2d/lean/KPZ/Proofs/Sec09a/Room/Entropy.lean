module

public import KPZ.Statements.Sec09a.Information
import KPZ.Proofs.Foundations.Entropy.Variational
import KPZ.Proofs.Sec08.TailsHeight.ExpMoment

/-!
# Entropy transfer of a profile tail

The entropy and first-moment estimates in
Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem profile_cost_tail {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω) {k : ℝ}
    (ht : ∀ z : ℝ, 0 ≤ z →
      Q.real {ω | z < W ω} ≤ 2 * Real.exp (-(k * min (z ^ 2) z))) :
    ∀ x : ℝ, 0 ≤ x → Q {ω | x < min (W ω ^ 2) (W ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-k * x)) := by
  intro x hx
  let z := max x (Real.sqrt x)
  have hz : 0 ≤ z := hx.trans (le_max_left _ _)
  have he : min (z ^ 2) z = x := by
    rcases le_total x (Real.sqrt x) with h | h
    · rw [show z = Real.sqrt x from max_eq_right h, Real.sq_sqrt hx, min_eq_left h]
    · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2
      rw [Real.sq_sqrt hx] at hsq
      rw [show z = x from max_eq_left h, min_eq_right hsq]
  have hsub : {ω | x < min (W ω ^ 2) (W ω)} ⊆ {ω | z < W ω} := by
    intro ω hω
    change x < min (W ω ^ 2) (W ω) at hω
    rw [lt_min_iff] at hω
    change max x (Real.sqrt x) < W ω
    have hh : Real.sqrt x < W ω := by
      by_contra! h
      have hh := pow_le_pow_left₀ (hW ω) h 2
      rw [Real.sq_sqrt hx] at hh
      exact (not_le_of_gt hω.1) hh
    exact max_lt hω.2 hh
  refine (measure_mono hsub).trans ?_
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top Q _) (by positivity)).mpr
  simpa only [he, neg_mul, measureReal_def] using ht z hz

private theorem profile_cost_control {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    w ≤ δ + min (w ^ 2) w / δ := by
  by_cases hwδ : w ≤ δ
  · have h : 0 ≤ min (w ^ 2) w / δ := by positivity
    linarith
  · have h₁ : w ≤ w ^ 2 / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
    have h₂ : w ≤ w / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
    rw [← min_div_div_right hδ.le]
    exact (le_min h₁ h₂).trans (by linarith)

/-- A two-sided profile tail under the redraw law bounds the first moment
of its absolute deviation under the actual law. The free positive parameter
`δ` can be chosen uniformly before averaging over the cut positions. -/
public theorem profile_entropy_bound {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hKL : klDiv P Q ≠ ⊤)
    {W : Ω → ℝ} (hWm : Measurable W) (hW : ∀ ω, 0 ≤ W ω)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ht : ∀ z : ℝ, 0 ≤ z →
      Q.real {ω | z < W ω} ≤ 2 * Real.exp (-(k * min (z ^ 2) z))) :
    Integrable W P ∧ ∫ ω, W ω ∂P ≤ δ + ((klDiv P Q).toReal + Real.log 3) / (k / 2 * δ) := by
  let Y : Ω → ℝ := fun ω => min (W ω ^ 2) (W ω)
  have hY₀ (ω : Ω) : 0 ≤ Y ω := le_min (sq_nonneg _) (hW ω)
  have hYm : Measurable Y := (hWm.pow_const 2).min hWm
  let r := k / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrk : r < k := by dsimp only [r]; linarith
  have hex := TailsHeight.lintegral_exp_le_of_tail hYm hY₀ (by norm_num : (0 : ℝ) ≤ 2)
    hr hrk (profile_cost_tail hW ht)
  have hconst : 1 + 2 * r / (k - r) = 3 := by dsimp only [r]; field_simp; ring
  rw [hconst] at hex
  let X : Ω → ℝ := fun ω => r * Y ω
  have hXm : Measurable X := hYm.const_mul r
  have hX₀ (ω : Ω) : 0 ≤ X ω := mul_nonneg hr.le (hY₀ ω)
  have hXexp : Integrable (fun ω => Real.exp (X ω)) Q :=
    (lintegral_ofReal_ne_top_iff_integrable (Real.measurable_exp.comp hXm).aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hex)
  have hXexp' : (∫ ω, Real.exp (X ω) ∂Q) ≤ 3 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3),
      ofReal_integral_eq_lintegral_ofReal hXexp (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact hex
  have hpos : 0 < ∫ ω, Real.exp (X ω) ∂Q := by
    have hle : (∫ _ : Ω, (1 : ℝ) ∂Q) ≤ ∫ ω, Real.exp (X ω) ∂Q :=
      integral_mono (integrable_const _) hXexp (fun ω => Real.one_le_exp (hX₀ ω))
    rw [integral_const, probReal_univ, one_smul] at hle
    exact zero_lt_one.trans_le hle
  obtain ⟨hXi, hXb, _⟩ := (entropyInequality Ω Q P hKL).1 X hXm hXexp
  simp only [max_eq_left (hX₀ _)] at hXi hXb
  have hYi : Integrable Y P := by
    have h := hXi.const_mul r⁻¹
    simpa only [X, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using h
  have hmean : ∫ ω, Y ω ∂P ≤ ((klDiv P Q).toReal + Real.log 3) / r := by
    change (∫ ω, r * Y ω ∂P) ≤ _ at hXb
    rw [integral_const_mul] at hXb
    exact (le_div_iff₀ hr).mpr (by linarith only [hXb, Real.log_le_log hpos hXexp'])
  have hbound : ∀ ω, W ω ≤ δ + Y ω / δ := fun ω => profile_cost_control (hW ω) hδ hδ₁
  have hdom : Integrable (fun ω => δ + Y ω / δ) P :=
    (integrable_const δ).add (hYi.div_const δ)
  have hWi : Integrable W P := hdom.mono' hWm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hW ω)]
    exact hbound ω)
  refine ⟨hWi, (integral_mono hWi hdom hbound).trans ?_⟩
  rw [integral_add (integrable_const _) (hYi.div_const δ), integral_const,
    probReal_univ, one_smul, integral_div]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right hmean hδ.le).trans_eq
    (div_div _ _ _))

end KPZ.Room
