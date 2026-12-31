module

public import KPZ.Proofs.Sec06.ShortInitial.SampleLaw
import KPZ.Proofs.Sec06.ShortInitial.FreeRatio
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The random normalizer and the pointwise polynomial replacement in Step 6. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

@[expose] public noncomputable def normalizer (l : ℝ≥0∞) (T : ℝ) (h : Height) :=
  ∫ x, ratio l T x ∂maximiser (1+T) h 0

variable {l : ℝ≥0∞} {T : ℝ} {h : Height}

public theorem centered_integral (hl : 1 ≤ l) (T : ℝ) (h : Height)
    [IsProbabilityMeasure (maximiser (1+T) h 0)] :
    (∫ x, ratio l T x - 1 ∂maximiser (1+T) h 0) = normalizer l T h - 1 := by
  have hi : Integrable (ratio l T) (maximiser (1+T) h 0) := by
    refine Integrable.of_bound (ratio_measurable l T).aestronglyMeasurable 2
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (ratio_pos_le_two hl T x).1]
    exact (ratio_pos_le_two hl T x).2
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rfl

public theorem normalizer_data (hl : 1 ≤ l) (hlt : l < ⊤) (hT : T ∈ Icc 0 1)
    (hh : IsPeriodic l h) [IsProbabilityMeasure (maximiser 1 h 0)]
    [IsProbabilityMeasure (maximiser (1+T) h 0)] :
    normalizer l T h ∈ Icc (0 : ℝ) 2 ∧
    ∀ f : Plane → ℝ, Measurable f → IsPeriodic l f → (∀ x, |f x| ≤ 1) →
      (∫ x, ratio l T x * f x ∂maximiser (1+T) h 0) =
        normalizer l T h * ∫ x, f x ∂maximiser 1 h 0 := by
  have he : ratio l T = Expansion.shortInitialRatio l T := by
    funext x
    simp only [ratio, ite_eq_left hT, ite_eq_right hlt.ne]
  obtain ⟨hz, hu, hnorm⟩ := Expansion.shortInitial_normalizer hl hlt hT hh
  have hhZ : normalizer l T h * Real.exp (smoothedHeight (1+T) h 0 - smoothedHeight 1 h 0) = 1 :=
    by unfold normalizer; rw [he]; exact hnorm
  refine ⟨by unfold normalizer; rw [he]; exact ⟨hz.le, hu⟩, ?_⟩
  have changePart (g : Plane → ℝ) (hg : Measurable g) (hp : IsPeriodic l g) :
      (∫⁻ x, ENNReal.ofReal (ratio l T x * g x) ∂maximiser (1+T) h 0).toReal =
      normalizer l T h * (∫⁻ x, ENNReal.ofReal (g x) ∂maximiser 1 h 0).toReal := by
    rw [Expansion.shortInitial_lintegral_change hl hlt hT hh hg.ennreal_ofReal
      (fun x β => by rw [hp β β.property x]), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc, hhZ, one_mul]
    simp_rw [ENNReal.ofReal_mul (ratio_pos_le_two hl T _).1.le, he]
  intro f hf hp hb
  have hi : Integrable f (maximiser 1 h 0) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  have hr : Integrable (fun x => ratio l T x * f x) (maximiser (1+T) h 0) := by
    refine Integrable.of_bound ((ratio_measurable l T).mul hf).aestronglyMeasurable 2
      (ae_of_all _ fun x => ?_)
    obtain ⟨hpos, hu⟩ := ratio_pos_le_two hl T x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact (mul_le_of_le_one_right hpos.le (hb x)).trans hu
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hr,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, mul_sub, changePart f hf hp]
  simp_rw [← mul_neg]
  rw [changePart (fun x => -f x) hf.neg (fun β hβ x => by simp only [hp β hβ x])]

variable {Ω : Type} {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace l → Ω → ℝ} {z : Height × (Ω × Ω)}

public theorem sample_replacement (hl : 1 ≤ l) (hlt : l < ⊤) (hT : T ∈ Icc 0 1)
    (a : ObservationShape) (k : ℕ)
    (hz : IsPeriodic l z.1 ∧ ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i))
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) (hp : IsPeriodicTest l f)
    (hb : ∀ X, |f X| ≤ 1) :
    |observationSampleIntegral η d v ξ T a f z -
      ∑ s ∈ terms a k, scalar a k s *
        observationSampleIntegral η d v ξ T (augmented a s)
          (fun X => weight a s l T X * f (forget a s X)) z| ≤
      a.initialShort * |heightFactor η d v ξ T a z| * |normalizer l T z.1 - 1|^(2*k+2) := by
  let μ := observationMaximiser η d v ξ T z
  let _ : ∀ i, IsProbabilityMeasure (μ i) := hz.2
  have h₀ : μ 0 = maximiser (1+T) z.1 0 := by simp [μ, observationMaximiser]
  have h₁ : μ 1 = maximiser 1 z.1 0 := by simp [μ, observationMaximiser]
  let _ : IsProbabilityMeasure (maximiser (1+T) z.1 0) := h₀ ▸ (show IsProbabilityMeasure (μ 0) from hz.2 0)
  let _ : IsProbabilityMeasure (maximiser 1 z.1 0) := h₁ ▸ (show IsProbabilityMeasure (μ 1) from hz.2 1)
  obtain ⟨hZ, hc⟩ := normalizer_data hl hlt hT hz.1
  let Z := normalizer l T z.1
  let H := heightFactor η d v ξ T a z
  let I := ∫ X, f X ∂Measure.pi (fun i => μ (a.group i))
  have hI : |I| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := Measure.pi (fun i => μ (a.group i))) (f := f)
      (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hb X))
  have he (s : ℕ) :
      observationSampleIntegral η d v ξ T (augmented a s)
        (fun X => weight a s l T X * f (forget a s X)) z =
      H * (((Z-1)^s * Z^a.initialShort) * I) := by
    have ht := transfer a s hl T μ Z (by rw [h₀]; exact centered_integral hl T z.1)
      (by rw [h₀,h₁]; exact hc) f hf hp hb
    exact congrArg (H * ·) ht
  let Q := Expansion.shortInitialPolynomial a.initialShort k
  have hpoly : Q.eval (Z-1) = ∑ s ∈ terms a k, scalar a k s * (Z-1)^s :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Expansion.shortInitialPolynomial_degree _ _)) _
  simp_rw [he]
  have hsum : (∑ s ∈ terms a k, scalar a k s * (H * (((Z-1)^s * Z^a.initialShort) * I))) =
      H * I * (Z^a.initialShort * Q.eval (Z-1)) := by
    rw [hpoly, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  change |H * I - H * I * _| ≤ _
  rw [← mul_one_sub, abs_mul, abs_mul]
  have hr := Expansion.shortInitialPolynomial_remainder a.initialShort k hZ
  refine (mul_le_mul (mul_le_of_le_one_right (abs_nonneg H) hI) hr
    (abs_nonneg _) (abs_nonneg _)).trans ?_
  exact le_of_eq (by unfold H; ring)

end KPZ.ShortInitial
