module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.MomentBounds
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Taylor

/-!
# Moments for the derivatives of the mass functional

Combining the polynomial envelope with the moments of the coordinates and
their inverses bounds the Taylor coefficients and the cubic remainder.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace KPZ.Foundations.InterpolationMain

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {k : ℕ} {a b : I → Ω → Fin k → ℝ} {D : I → ℝ≥0∞}
variable {Φ : (Fin k → ℝ) → ℝ}

/-- The endpoint growth envelope has uniform moments. -/
public theorem envelope_moments
    (ha : ∀ j, MomentBound P (fun i ω => a i ω j) (fun _ => 1))
    (hb : ∀ j, MomentBound P (fun i ω => b i ω j) (fun _ => 1))
    (hai : ∀ j, MomentBound P (fun i ω => (a i ω j)⁻¹) (fun _ => 1))
    (hbi : ∀ j, MomentBound P (fun i ω => (b i ω j)⁻¹) (fun _ => 1)) :
    MomentBound P (fun i ω => massEnvelope (a i ω) (b i ω)) (fun _ => 1) :=
  (MomentBound.constant 1).add (MomentBound.sum fun j _ =>
    (((ha j).add (hai j)).add (hb j)).add (hbi j))

public theorem vector_increment_moments
    (hm₁ : ∀ i, Measurable (a i)) (hm₂ : ∀ i, Measurable (b i))
    (h : ∀ j, MomentBound P (fun i ω => b i ω j - a i ω j) D) :
    MomentBound P (fun i ω => ‖b i ω - a i ω‖) D := by
  have hh (j : Fin k) : MomentBound P (fun i ω => ‖b i ω j - a i ω j‖) D :=
    (h j).mono (fun i => (h j).1 i |>.norm) (fun _ => ae_of_all _ fun _ => (norm_norm _).le)
  exact (MomentBound.sum (s := Finset.univ) fun j _ => hh j).mono
    (fun i => ((hm₂ i).sub (hm₁ i)).norm.aestronglyMeasurable) (fun i => ae_of_all _ fun ω => by
      have h' : ‖b i ω - a i ω‖ ≤ ∑ j, ‖b i ω j - a i ω j‖ :=
        (pi_norm_le_iff_of_nonneg (x := b i ω - a i ω)
          (show 0 ≤ ∑ j, ‖b i ω j - a i ω j‖ from Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun j =>
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      simpa only [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] using h')

omit [IsProbabilityMeasure P] in
public theorem aeMeasurable_derivative
    (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k)) {j : ℕ} (hj : j ≤ 3)
    (w : Fin j → Fin k → ℝ) (hm : ∀ i, Measurable (a i))
    (hp : ∀ i, ∀ᵐ ω ∂P, a i ω ∈ positiveOrthant k) :
    ∀ i, AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ j Φ (a i ω) w) P := by
  obtain ⟨Q, hQ, he⟩ := measurable_mass_derivative hf hj w
  exact fun i => (hQ.comp (hm i)).aestronglyMeasurable.congr
    ((hp i).mono fun _ h => he _ h)

public theorem derivative_moments (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k))
    {j N : ℕ} (hj : j ≤ 3) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ j Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    (w : Fin j → Fin k → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1) (hm : ∀ i, Measurable (a i))
    (hp : ∀ i, ∀ᵐ ω ∂P, a i ω ∈ positiveOrthant k)
    (he : MomentBound P (fun i ω => massEnvelope (a i ω) (a i ω)) (fun _ => 1)) :
    MomentBound P (fun i ω => iteratedFDeriv ℝ j Φ (a i ω) w) (fun _ => 1) := by
  have hc : MomentBound P (fun (_ : I) (_ : Ω) => C) (fun _ => 1) := MomentBound.constant C
  have hE := hc.mul (he.power N)
  have he' : MomentBound P (fun i ω => C * massEnvelope (a i ω) (a i ω) ^ N) (fun _ => 1) := by
    simpa only [one_pow, mul_one] using hE
  refine he'.mono (aeMeasurable_derivative hf hj w hm hp) fun i => ?_
  filter_upwards [hp i] with ω hω
  have hprod : ∏ p, ‖w p‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hw p)
  have h := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ j Φ (a i ω)) w
  have hN : 0 ≤ 1 + ∑ p, (a i ω p + (a i ω p)⁻¹) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun p _ =>
      add_nonneg (hω p).le (inv_nonneg.mpr (hω p).le))
  have henv : 1 + ∑ p, (a i ω p + (a i ω p)⁻¹) ≤ massEnvelope (a i ω) (a i ω) := by
    apply add_le_add_right
    exact Finset.sum_le_sum fun p _ =>
      (le_add_of_nonneg_right (hω p).le).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr (hω p).le))
  rw [Real.norm_of_nonneg (mul_nonneg hC (pow_nonneg (hN.trans henv) _))]
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) hprod).trans
    ((hg _ hω).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN henv _) hC)))

public theorem derivative_increment_moments (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k))
    {j N : ℕ} (hj : j < 3) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ (j + 1) Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    (w : Fin j → Fin k → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hm₁ : ∀ i, Measurable (a i)) (hm₂ : ∀ i, Measurable (b i))
    (hp₁ : ∀ i, ∀ᵐ ω ∂P, a i ω ∈ positiveOrthant k)
    (hp₂ : ∀ i, ∀ᵐ ω ∂P, b i ω ∈ positiveOrthant k)
    (he : MomentBound P (fun i ω => massEnvelope (a i ω) (b i ω)) (fun _ => 1))
    (hi : MomentBound P (fun i ω => ‖b i ω - a i ω‖) D) :
    MomentBound P (fun i ω => iteratedFDeriv ℝ j Φ (b i ω) w -
      iteratedFDeriv ℝ j Φ (a i ω) w) D := by
  have hc : MomentBound P (fun (_ : I) (_ : Ω) => C) (fun _ => 1) := MomentBound.constant C
  have hb : MomentBound P (fun i ω => C * massEnvelope (a i ω) (b i ω) ^ N *
      ‖b i ω - a i ω‖) D := by simpa only [one_pow, one_mul] using (hc.mul (he.power N)).mul hi
  refine hb.mono (fun i => (aeMeasurable_derivative hf hj.le w hm₂ hp₂ i).sub
    (aeMeasurable_derivative hf hj.le w hm₁ hp₁ i)) fun i => ?_
  filter_upwards [hp₁ i, hp₂ i] with ω h₁ h₂
  let L := iteratedFDeriv ℝ j Φ (b i ω) - iteratedFDeriv ℝ j Φ (a i ω)
  have hL : ‖L‖ ≤ C * massEnvelope (a i ω) (b i ω) ^ N * ‖b i ω - a i ω‖ :=
    mass_derivative_increment hf hj hC hg h₁ h₂
  have hprod : ∏ p, ‖w p‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hw p)
  rw [← sub_apply, Real.norm_of_nonneg ((norm_nonneg L).trans hL)]
  exact (ContinuousMultilinearMap.le_opNorm L w).trans
    ((mul_le_of_le_one_right (norm_nonneg L) hprod).trans hL)

end KPZ.Foundations.InterpolationMain
