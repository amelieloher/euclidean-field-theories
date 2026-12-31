module

public import KPZ.Proofs.Sec05.ContactSquare.Cancellation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating the separated and exceptional estimates

The split in Step 2 of the proof of Proposition 5.13 is along a set of centers independent
of both difference variables. On its complement the constant part of the
density cancels against the signed profiles.
-/

open Filter MeasureTheory Set

namespace KPZ.ContactSquare

public theorem integrate_near_far {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) [IsFiniteMeasure μ] (ν : Measure Z) [SigmaFinite ν]
    {N : Set Y} (hN : MeasurableSet N) {f : Z → ℝ} (hf : Integrable f ν)
    (hf₀ : (∫ z, f z ∂ν) = 0)
    {H : Y × (Z × Z) → ℝ} (hH : Measurable H)
    (hI : Integrable (fun p => f p.2.1 * f p.2.2 * H p) (μ.prod (ν.prod ν)))
    {A E : ℝ} (hE : 0 ≤ E)
    (hnear : ∀ z z', f z ≠ 0 → f z' ≠ 0 → (∫ y in N, |H (y, z, z')| ∂μ) ≤ A)
    (K : Y → ℝ)
    (hfar : ∀ᵐ y ∂μ.restrict Nᶜ, ∀ z z', f z ≠ 0 → f z' ≠ 0 → |H (y, z, z') - K y| ≤ E) :
    |∫ y, ∫ p, f p.1 * f p.2 * H (y, p) ∂ν.prod ν ∂μ| ≤
      (A + E * μ.real univ) * (∫ z, |f z| ∂ν) ^ 2 := by
  let F (y : Y) (p : Z × Z) := f p.1 * f p.2 * H (y, p)
  let U := ν.prod ν
  let J := (∫ z, |f z| ∂ν) ^ 2
  have hJ : 0 ≤ J := sq_nonneg _
  have hAbs : Integrable (fun p : Z × Z => |f p.1| * |f p.2|) U := hf.abs.mul_prod hf.abs
  have heAbs : (∫ p : Z × Z, |f p.1| * |f p.2| ∂U) = J := by
    rw [integral_prod_mul (fun z => |f z|) (fun z => |f z|)]
    exact (sq _).symm
  have hnearI : Integrable (Function.uncurry F) ((μ.restrict N).prod U) :=
    hI.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hfarI : Integrable (Function.uncurry F) ((μ.restrict Nᶜ).prod U) :=
    hI.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hnearB : |∫ y in N, ∫ p, F y p ∂U ∂μ| ≤ A * J := by
    calc
      _ = |∫ p, ∫ y in N, F y p ∂μ ∂U| := by rw [integral_integral_swap hnearI]
      _ ≤ ∫ p, |∫ y in N, F y p ∂μ| ∂U := abs_integral_le_integral_abs
      _ ≤ ∫ p, A * (|f p.1| * |f p.2|) ∂U := by
        apply integral_mono (hnearI.integral_prod_right.abs) (hAbs.const_mul A)
        intro p
        change |∫ y in N, F y p ∂μ| ≤ A * (|f p.1| * |f p.2|)
        rw [show (∫ y in N, F y p ∂μ) = f p.1 * f p.2 * ∫ y in N, H (y, p) ∂μ by
          exact integral_const_mul _ _]
        rw [abs_mul, abs_mul, mul_comm A]
        by_cases hp : f p.1 = 0 ∨ f p.2 = 0
        · rcases hp with hp | hp <;> simp [hp]
        · have h₁ : f p.1 ≠ 0 := fun h => hp (Or.inl h)
          have h₂ : f p.2 ≠ 0 := fun h => hp (Or.inr h)
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          exact abs_integral_le_integral_abs.trans (hnear p.1 p.2 h₁ h₂)
      _ = _ := by rw [integral_const_mul, heAbs]
  have hfarB : |∫ y in Nᶜ, ∫ p, F y p ∂U ∂μ| ≤ E * μ.real univ * J := by
    calc
      _ ≤ ∫ y in Nᶜ, |∫ p, F y p ∂U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y in Nᶜ, E * J ∂μ := by
        apply integral_mono_ae (hfarI.integral_prod_left.abs) (integrable_const _)
        filter_upwards [hfar] with y hy
        have h := integral_two_difference_cancellation hf hf hf₀
          (hH.comp (measurable_const.prodMk measurable_id)) (K := K y) hy
        exact h.2.trans_eq (by simp only [J, pow_two])
      _ ≤ _ := by
        rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
        have hμ : μ.real Nᶜ ≤ μ.real univ :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
        exact (mul_le_mul_of_nonneg_right hμ (mul_nonneg hE hJ)).trans_eq (by ring)
  change |∫ y, ∫ p, F y p ∂U ∂μ| ≤ (A + E * μ.real univ) * J
  rw [← integral_add_compl hN hI.integral_prod_left]
  exact (abs_add_le ..).trans ((add_le_add hnearB hfarB).trans_eq (by ring))

end KPZ.ContactSquare
