module

public import KPZ.Proofs.Sec05.Gauss.PairMoments
public import KPZ.Proofs.Sec05.Gauss.ContactAssembly
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice

/-!
Passage from planar moments to real integrals of periodic weights in configuration
space. The weighted estimate permits overlaps of pairs at one endpoint.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal

namespace KPZ

/-- Distinct increasing pairs have an endpoint of the second pair outside the first. -/
public theorem gauss_pair_free_endpoint {n : ℕ} {e f : GaussPair n} (hef : e ≠ f) :
    ∃ k : Fin n, (k = f.1.1 ∨ k = f.1.2) ∧ k ≠ e.1.1 ∧ k ≠ e.1.2 := by
  by_contra hn
  push Not at hn
  have H (k : Fin n) (hk : k = f.1.1 ∨ k = f.1.2) : k = e.1.1 ∨ k = e.1.2 := by
    by_cases h : k = e.1.1
    · exact Or.inl h
    · exact Or.inr (hn k hk h)
  rcases H f.1.1 (Or.inl rfl) with h₀ | h₀ <;>
    rcases H f.1.2 (Or.inr rfl) with h₁ | h₁
  · exact (ne_of_lt f.2) (h₀.trans h₁.symm)
  · exact hef (Subtype.ext (Prod.ext h₀.symm h₁.symm))
  · exact (not_lt_of_ge (le_of_lt e.2)) (h₀ ▸ h₁ ▸ f.2)
  · exact (ne_of_lt f.2) (h₀.trans h₁.symm)

private theorem gauss_periodized_nonneg {l : ℝ≥0∞} {F : Plane → ℝ}
    (hF : ∀ z, 0 ≤ F z) (z : Plane) : 0 ≤ periodize l F z :=
  tsum_nonneg fun _ => hF _

/-- Integrating one free coordinate controls a nonnegative real weighted moment. -/
public theorem gauss_real_pair_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {l : ℝ≥0∞}, 2 ≤ l → 2 ≤ l.toReal →
      ∀ (e : GaussPair n) (c : Plane) (k : Fin n), k = e.1.1 ∨ k = e.1.2 →
      ∀ {F : Plane → ℝ}, Measurable F → (∀ z, 0 ≤ F z) →
      (∀ z, 3 / 4 ≤ ‖z‖ → F z = 0) →
      ∀ {p : ℝ}, 0 < p → Integrable (fun z => F z ^ p) →
      ∀ {A : GaussianConfigSpace n → ℝ}, Measurable A → (∀ x, 0 ≤ A x) →
      (∀ X y, A (toLp 2 (Function.update X k y)) = A (toLp 2 X)) →
      Integrable A (stdGaussian (GaussianConfigSpace n)) →
      let G (x : GaussianConfigSpace n) :=
        periodize l F (gaussPairDisplacement e.1.1 e.1.2 x - c) ^ p
      Integrable (fun x => A x * G x) (stdGaussian (GaussianConfigSpace n)) ∧
        (∫ x, A x * G x ∂stdGaussian (GaussianConfigSpace n)) ≤
          C * (∫ z, F z ^ p) * ∫ x, A x ∂stdGaussian (GaussianConfigSpace n) := by
  obtain ⟨K, hK, hmoment⟩ := gauss_weighted_pair_moment
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n l hl₀ hl e c k hk F hF hF₀ hFs p hp hFi A hA hA₀ hAf hAi
  let μ := stdGaussian (GaussianConfigSpace n)
  let G (x : GaussianConfigSpace n) := periodize l F (gaussPairDisplacement e.1.1 e.1.2 x - c) ^ p
  let H (z : Plane) := ENNReal.ofReal (F z ^ p)
  let B (X : Fin n → Plane) := ENNReal.ofReal (A (toLp 2 X))
  have hTo : Measurable (@toLp 2 (Fin n → Plane)) := by fun_prop
  have hH : Measurable H := ENNReal.measurable_ofReal.comp (hF.pow_const p)
  have hB : Measurable B := ENNReal.measurable_ofReal.comp (hA.comp hTo)
  have hBf (X : Fin n → Plane) (y : Plane) : B (Function.update X k y) = B X :=
    congrArg ENNReal.ofReal (hAf X y)
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hG : Measurable G := by
    apply Measurable.pow_const
    exact Measurable.tsum (fun β : lattice l => hF.comp
      ((gaussPairDisplacement e.1.1 e.1.2).continuous.measurable.sub_const c |>.sub_const (β : Plane)))
  have hG₀ (x : GaussianConfigSpace n) : 0 ≤ G x :=
    Real.rpow_nonneg (gauss_periodized_nonneg hF₀ _) _
  have hBound := hmoment hl₀ (ne_of_lt e.2) hk c hH hB hBf
  have hAi' : (∫⁻ X, B X ∂stdGaussianConfig n) = ENNReal.ofReal (∫ x, A x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA₀)]
    rw [← gauss_config_toLp n]
    exact (lintegral_map (f := fun x => ENNReal.ofReal (A x))
      (ENNReal.measurable_ofReal.comp hA) hTo).symm
  have hFi' : (∫⁻ z, H z) = ENNReal.ofReal (∫ z, F z ^ p) :=
    (ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ fun z => Real.rpow_nonneg (hF₀ z) _)).symm
  have hI : (∫⁻ x, ENNReal.ofReal (A x * G x) ∂μ) ≤
      K * ENNReal.ofReal (∫ z, F z ^ p) * ENNReal.ofReal (∫ x, A x ∂μ) := by
    change (∫⁻ x, ENNReal.ofReal (A x * G x) ∂stdGaussian (GaussianConfigSpace n)) ≤ _
    rw [← hAi', ← hFi', ← gauss_config_toLp n,
      lintegral_map (f := fun x => ENNReal.ofReal (A x * G x))
        (ENNReal.measurable_ofReal.comp (hA.mul hG)) hTo]
    refine le_trans (le_of_eq ?_) hBound
    apply lintegral_congr
    intro X
    rw [ENNReal.ofReal_mul (hA₀ _)]
    congr 1
    exact gauss_periodized_positive_power hl hFs hp _
  have hh : K * ENNReal.ofReal (∫ z, F z ^ p) * ENNReal.ofReal (∫ x, A x ∂μ) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hAG (x : GaussianConfigSpace n) : 0 ≤ A x * G x := mul_nonneg (hA₀ x) (hG₀ x)
  have hi : Integrable (fun x => A x * G x) μ :=
    ⟨(hA.mul hG).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hAG)).2
      (hI.trans_lt hh)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hAG)] at hI
  have Hnonneg : 0 ≤ ∫ z, F z ^ p := integral_nonneg fun z => Real.rpow_nonneg (hF₀ z) _
  have Anonneg : 0 ≤ ∫ x, A x ∂μ := integral_nonneg hA₀
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal Hnonneg, ENNReal.toReal_ofReal Anonneg,
    ENNReal.toReal_ofReal (integral_nonneg hAG)] using ENNReal.toReal_mono hh.ne hI

end KPZ
