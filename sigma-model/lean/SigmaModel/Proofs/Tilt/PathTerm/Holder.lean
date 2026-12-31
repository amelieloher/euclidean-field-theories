module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Hölder's inequality for an average of integrals (for `TiltPathTerm`, P2:L5719–5733)

The probability is "a uniform index, then the measure of the index". The first two lemmas are
general; the third is the form of the path sum: one factor at the exponent `s/p`, two gains at
twice the conjugate exponent and one event.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- Hölder's inequality for finitely many factors, integrals and a finite sum over an index. -/
theorem sum_lintegral_prod_rpow_le {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
    (Q : ι → Measure Ω) (f : κ → ι → Ω → ℝ≥0∞) (hf : ∀ j i, AEMeasurable (f j i) (Q i))
    (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    ∑ i, ∫⁻ ω, ∏ j, f j i ω ^ w j ∂Q i ≤ ∏ j, (∑ i, ∫⁻ ω, f j i ω ∂Q i) ^ w j := by
  let : MeasurableSpace ι := ⊤
  have h1 : ∀ i, ∫⁻ ω, ∏ j, f j i ω ^ w j ∂Q i ≤ ∏ j, (∫⁻ ω, f j i ω ∂Q i) ^ w j :=
    fun i => ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun j _ => hf j i) hw1
      fun j _ => hw j
  have h2 := ENNReal.lintegral_prod_norm_pow_le (μ := Measure.count (α := ι)) Finset.univ
    (f := fun j i => ∫⁻ ω, f j i ω ∂Q i)
    (fun j _ => (measurable_from_top).aemeasurable) hw1 fun j _ => hw j
  simp only [lintegral_count, tsum_fintype] at h2
  exact (Finset.sum_le_sum fun i _ => h1 i).trans h2

/-- The same for averages over a non-empty finite index set. -/
theorem average_lintegral_prod_rpow_le {ι κ Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [MeasurableSpace Ω]
    (Q : ι → Measure Ω) (f : κ → ι → Ω → ℝ≥0∞) (hf : ∀ j i, AEMeasurable (f j i) (Q i))
    (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    (∑ i, ∫⁻ ω, ∏ j, f j i ω ^ w j ∂Q i) / Fintype.card ι ≤
      ∏ j, ((∑ i, ∫⁻ ω, f j i ω ∂Q i) / Fintype.card ι) ^ w j := by
  have hpow : ∀ (x : ℝ≥0∞) (t : Finset κ), ∏ j ∈ t, x ^ w j = x ^ ∑ j ∈ t, w j := by
    intro x t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih,
        ENNReal.rpow_add_of_nonneg _ _ (hw a) (Finset.sum_nonneg fun j _ => hw j)]
  have h : ∏ j, ((∑ i, ∫⁻ ω, f j i ω ∂Q i) / Fintype.card ι) ^ w j =
      (∏ j, (∑ i, ∫⁻ ω, f j i ω ∂Q i) ^ w j) / Fintype.card ι := by
    simp only [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (hw _), Finset.prod_mul_distrib]
    rw [hpow, hw1, ENNReal.rpow_one]
  rw [h]
  exact ENNReal.div_le_div_right (sum_lintegral_prod_rpow_le Q f hf w hw hw1) _

/-- Concavity of a power `s ≤ 1` for an average. -/
theorem average_rpow_le_rpow_average {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ≥0∞)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ i, a i ^ s) / Fintype.card ι ≤ ((∑ i, a i) / Fintype.card ι) ^ s := by
  have h := average_lintegral_prod_rpow_le (ι := ι) (κ := Fin 2) (Ω := Unit)
    (fun _ => Measure.dirac ()) (fun j i _ => ![a i, 1] j) (fun _ _ => aemeasurable_const)
    ![s, 1 - s] (fun j => by fin_cases j <;> simp [hs, hs1]) (by simp [Fin.sum_univ_two])
  have hn : ((Fintype.card ι : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  simpa [Fin.prod_univ_two, Finset.card_univ, ENNReal.div_self hn (ENNReal.natCast_ne_top _)]
    using h

namespace TiltPathTerm

/-- Hölder with the exponents `s/p`, `2/e`, `2/e`, `1/e`, where `p/s + 2e = 1`: one factor `m`,
two gains `g₁, g₂` at the order `p/e`, and the event `R`. -/
theorem average_holder {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (Q : ι → Measure Ω) (F m g₁ g₂ : ι → Ω → ℝ≥0∞) (R : ι → Set Ω)
    (hm : ∀ i, Measurable (m i)) (h1 : ∀ i, Measurable (g₁ i)) (h2 : ∀ i, Measurable (g₂ i))
    (hR : ∀ i, MeasurableSet (R i)) (p s e : ℝ) (hp : 0 < p) (hs : 0 < s) (he : 0 < e)
    (hsum : p/s + 2*e = 1) (K A₀ A₁ A₂ A₃ : ℝ≥0∞) (hK : K ≠ ∞)
    (hF : ∀ i ω, F i ω ≤ K * (m i ω ^ p * g₁ i ω ^ (p/2) * g₂ i ω ^ (p/2) *
      (R i).indicator 1 ω))
    (hA₀ : (∑ i, ∫⁻ ω, m i ω ^ s ∂Q i) / Fintype.card ι ≤ A₀)
    (hA₁ : (∑ i, ∫⁻ ω, g₁ i ω ^ (p/e) ∂Q i) / Fintype.card ι ≤ A₁)
    (hA₂ : (∑ i, ∫⁻ ω, g₂ i ω ^ (p/e) ∂Q i) / Fintype.card ι ≤ A₂)
    (hA₃ : (∑ i, Q i (R i)) / Fintype.card ι ≤ A₃) :
    (∑ i, ∫⁻ ω, F i ω ∂Q i) / Fintype.card ι ≤
      K * (A₀ ^ (p/s) * A₁ ^ (e/2) * A₂ ^ (e/2) * A₃ ^ e) := by
  let f : Fin 4 → ι → Ω → ℝ≥0∞ := fun j i ω =>
    ![m i ω ^ s, g₁ i ω ^ (p/e), g₂ i ω ^ (p/e), (R i).indicator 1 ω] j
  let w : Fin 4 → ℝ := ![p/s, e/2, e/2, e]
  have hf : ∀ j i, Measurable (f j i) := by
    intro j i
    fin_cases j
    · exact (hm i).pow_const s
    · exact (h1 i).pow_const (p/e)
    · exact (h2 i).pow_const (p/e)
    · exact measurable_const.indicator (hR i)
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    have : 0 ≤ p/s := by positivity
    have : 0 ≤ e/2 := by positivity
    fin_cases j
    exacts [‹0 ≤ p/s›, this, this, he.le]
  have hw1 : ∑ j, w j = 1 := by
    simp only [w, Fin.sum_univ_four]
    simp
    linarith
  have hprod : ∀ i ω, ∏ j, f j i ω ^ w j =
      m i ω ^ p * g₁ i ω ^ (p/2) * g₂ i ω ^ (p/2) * (R i).indicator 1 ω := by
    intro i ω
    have e1 : s * (p/s) = p := by field_simp
    have e2 : p/e * (e/2) = p/2 := by field_simp
    have e3 : (R i).indicator (1 : Ω → ℝ≥0∞) ω ^ e = (R i).indicator 1 ω := by
      by_cases h : ω ∈ R i
      · simp [h]
      · simp [h, ENNReal.zero_rpow_of_pos he]
    simp only [f, w, Fin.prod_univ_four, Matrix.cons_val]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, e1, e2, e3]
  have h := average_lintegral_prod_rpow_le Q f (fun j i => (hf j i).aemeasurable) w hw hw1
  have hI : ∀ i, ∫⁻ ω, F i ω ∂Q i ≤ K * ∫⁻ ω, ∏ j, f j i ω ^ w j ∂Q i := by
    intro i
    rw [← lintegral_const_mul' _ _ hK]
    exact lintegral_mono fun ω => (hF i ω).trans_eq (by rw [hprod])
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => hI i) _).trans ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  refine mul_le_mul_right (h.trans ?_) K
  simp only [Fin.prod_univ_four]
  have h3 : ∑ i, ∫⁻ ω, f 3 i ω ∂Q i = ∑ i, Q i (R i) :=
    Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hR i)
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ ?_) ?_) ?_
  · exact ENNReal.rpow_le_rpow hA₀ (hw 0)
  · exact ENNReal.rpow_le_rpow hA₁ (hw 1)
  · exact ENNReal.rpow_le_rpow hA₂ (hw 2)
  · rw [h3]; exact ENNReal.rpow_le_rpow hA₃ (hw 3)

end TiltPathTerm

end SigmaModel
