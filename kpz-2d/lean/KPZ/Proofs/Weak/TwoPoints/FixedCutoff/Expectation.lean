module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Quadratic
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.QuadDiff

/-!
# Paper 1, Remark 6.7, step 1: the expansion in expectation

For bounded random fields `V` and `L` with `|V - s L| ≤ D`, a test `|f| ≤ 1` for which the linear
term of `V` has mean zero:
`|E ∫ f tilt(V) - ∫ f - s² E ∫ f quad(L)| ≤ E[300 S_V³ + 12 D (S_V + s S_L)]`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {m : Measure α}
  {L : Ω → α → ℝ} {S : Ω → ℝ}

namespace IsBoundedField

variable (hL : IsBoundedField P L S)
include hL

theorem measurable_partition [SFinite m] : Measurable fun ω => partition m (L ω) :=
  ((Real.continuous_exp.measurable.comp hL.measurable_centred).stronglyMeasurable.integral_prod_right'
    (ν := m)).measurable

variable [IsProbabilityMeasure m]

theorem measurable_tilt' :
    Measurable (Function.uncurry fun ω (p : α × α) => tilt m (L ω) p) :=
  (Real.continuous_exp.measurable.comp hL.measurable_linTerm').div
    ((hL.measurable_partition.comp measurable_fst).pow_const 2)

theorem integrable_test_tilt [IsProbabilityMeasure P] {f : α × α → ℝ} (hf : Measurable f)
    (hf1 : ∀ p, |f p| ≤ 1) :
    Integrable (fun ω => ∫ p, f p * tilt m (L ω) p ∂(m.prod m)) P := by
  have hm : Measurable fun ω => ∫ p, f p * tilt m (L ω) p ∂(m.prod m) :=
    (((hf.comp measurable_snd).mul hL.measurable_tilt').stronglyMeasurable.integral_prod_right'
      (ν := m.prod m)).measurable
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hL.bound] with ω h
  rw [Real.norm_eq_abs]
  have hti := integral_tilt (m := m) (hL.measurable_slice ω) h
  calc |∫ p, f p * tilt m (L ω) p ∂(m.prod m)| ≤ ∫ p, |f p * tilt m (L ω) p| ∂(m.prod m) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p, tilt m (L ω) p ∂(m.prod m) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ?_
          (ae_of_all _ fun p => ?_)
        · exact Integrable.of_integral_ne_zero (by rw [hti]; exact one_ne_zero)
        · show |f p * tilt m (L ω) p| ≤ tilt m (L ω) p
          rw [abs_mul, abs_of_nonneg (tilt_nonneg p)]
          exact mul_le_of_le_one_left (tilt_nonneg p) (hf1 p)
    _ = 1 := hti

theorem integrable_test_linTerm [SFinite P] {f : α × α → ℝ} (hf : Measurable f)
    (hf1 : ∀ p, |f p| ≤ 1) :
    Integrable (fun ω => ∫ p, f p * linTerm m (L ω) p ∂(m.prod m)) P := by
  have hF : Integrable (Function.uncurry fun ω p => f p * linTerm m (L ω) p)
      (P.prod (m.prod m)) :=
    hL.integrable_prod_of_le_S (C := 4) ((hf.comp measurable_snd).mul
      hL.measurable_linTerm').aestronglyMeasurable (by
      filter_upwards [hL.bound] with ω h p
      change |f p * linTerm m (L ω) p| ≤ 4 * S ω
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 p)).trans (abs_linTerm_le h p))
  exact hF.integral_prod_left

theorem integrable_test_quadTerm [SFinite P] {f : α × α → ℝ} (hf : Measurable f)
    (hf1 : ∀ p, |f p| ≤ 1) :
    Integrable (fun ω => ∫ p, f p * quadTerm m (L ω) p ∂(m.prod m)) P := by
  have hF : Integrable (Function.uncurry fun ω p => f p * quadTerm m (L ω) p)
      (P.prod (m.prod m)) :=
    hL.integrable_prod_of_le (C := 12) ((hf.comp measurable_snd).mul
      hL.measurable_quadTerm').aestronglyMeasurable (by
      filter_upwards [hL.bound] with ω h p
      change |f p * quadTerm m (L ω) p| ≤ 12 * S ω ^ 2
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 p)).trans (abs_quadTerm_le h p))
  exact hF.integral_prod_left

end IsBoundedField

variable [IsProbabilityMeasure m]

/-- **The expansion in expectation.** -/
theorem abs_expectation_le [IsProbabilityMeasure P] {V : Ω → α → ℝ} {SV D : Ω → ℝ}
    (hV : IsBoundedField P V SV) (hL : IsBoundedField P L S) {s : ℝ} (hs : 0 ≤ s)
    (hD : ∀ᵐ ω ∂P, ∀ x, |V ω x - s * L ω x| ≤ D ω)
    (hint : Integrable (fun ω => 300 * SV ω ^ 3 + 12 * D ω * (SV ω + s * S ω)) P)
    {f : α × α → ℝ} (hf : Measurable f) (hf1 : ∀ p, |f p| ≤ 1)
    (hlin : ∫ ω, ∫ p, f p * linTerm m (V ω) p ∂(m.prod m) ∂P = 0) :
    |(∫ ω, ∫ p, f p * tilt m (V ω) p ∂(m.prod m) ∂P) - (∫ p, f p ∂(m.prod m)) -
        s ^ 2 * ∫ ω, ∫ p, f p * quadTerm m (L ω) p ∂(m.prod m) ∂P| ≤
      ∫ ω, (300 * SV ω ^ 3 + 12 * D ω * (SV ω + s * S ω)) ∂P := by
  have i1 := hV.integrable_test_tilt (m := m) hf hf1
  have i2 := hV.integrable_test_linTerm (m := m) hf hf1
  have i3 := (hL.integrable_test_quadTerm (m := m) hf hf1).const_mul (s ^ 2)
  have i12 : Integrable (fun ω => (∫ p, f p * tilt m (V ω) p ∂(m.prod m)) -
      ∫ p, f p ∂(m.prod m)) P := i1.sub (integrable_const _)
  have i123 : Integrable (fun ω => (∫ p, f p * tilt m (V ω) p ∂(m.prod m)) -
      (∫ p, f p ∂(m.prod m)) - ∫ p, f p * linTerm m (V ω) p ∂(m.prod m)) P := i12.sub i2
  have he : (∫ ω, ∫ p, f p * tilt m (V ω) p ∂(m.prod m) ∂P) - (∫ p, f p ∂(m.prod m)) -
      s ^ 2 * ∫ ω, ∫ p, f p * quadTerm m (L ω) p ∂(m.prod m) ∂P =
      ∫ ω, ((∫ p, f p * tilt m (V ω) p ∂(m.prod m)) - (∫ p, f p ∂(m.prod m)) -
        (∫ p, f p * linTerm m (V ω) p ∂(m.prod m)) -
        s ^ 2 * ∫ p, f p * quadTerm m (L ω) p ∂(m.prod m)) ∂P := by
    rw [integral_sub i123 i3, integral_sub i12 i2, integral_sub i1 (integrable_const _), hlin,
      integral_const, probReal_univ, one_smul, integral_const_mul, sub_zero]
  rw [he]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ((i123.sub i3).abs) hint ?_)
  filter_upwards [hV.bound, hL.bound, hD] with ω hb hbL hd
  exact abs_expansion_le (hV.measurable_slice ω) (hL.measurable_slice ω) hs hbL hb hd hf hf1

end KPZ.Weak.TwoPoints.FixedCutoff
