module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replacing the centered height by its linear approximation in the quadratic term. -/

public noncomputable section

open MeasureTheory

namespace KPZ.NormalizedTest

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem pair_integrable {h f : X → ℝ} (hh : Integrable h μ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x => h x*f x) μ :=
  (hh.abs.mul_const B).mono' (hh.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))

private theorem pair_bound {h f : X → ℝ} (hh : Integrable h μ)
    {B K : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) (hk : (∫ x, |h x| ∂μ) ≤ K) :
    |∫ x, h x*f x ∂μ| ≤ K*B := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖h x*f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, |h x| * B ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hh.abs.mul_const B)
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hk hB

private theorem pair_sub_bound {h f g : X → ℝ} (hh : Integrable h μ)
    (hf : Integrable (fun x => h x*f x) μ) (hg : Integrable (fun x => h x*g x) μ)
    {B K : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |f x-g x| ≤ B)
    (hk : (∫ x, |h x| ∂μ) ≤ K) :
    |(∫ x, h x*f x ∂μ) - ∫ x, h x*g x ∂μ| ≤ K*B := by
  rw [← integral_sub hf hg]
  simpa only [mul_sub] using pair_bound hh hB hb hk

theorem test_replacement {h w f g q : X → ℝ}
    (hh : Integrable h μ) (hw : Integrable w μ)
    (hf : Measurable f) (hg : Measurable g) (hq : Measurable q)
    {K R D E U : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hk : (∫ x, |h x| ∂μ) ≤ K) (hwk : (∫ x, |w x| ∂μ) ≤ 1)
    (hfb : ∀ x, |f x| ≤ R) (hgb : ∀ x, |g x| ≤ R) (hqb : ∀ x, |q x| ≤ U)
    (hfg : ∀ x, |f x-g x| ≤ D) (he : ∀ x, |f x-g x-q x| ≤ E) :
    |((∫ x, h x*f x ∂μ) + (1/2 : ℝ)*(∫ x, h x*f x^2 ∂μ) -
        (∫ x, h x*f x ∂μ)*(∫ x, w x*f x ∂μ)) -
      ((∫ x, h x*g x ∂μ) + (∫ x, h x*q x ∂μ) + (1/2 : ℝ)*(∫ x, h x*g x^2 ∂μ) -
        (∫ x, h x*g x ∂μ)*(∫ x, w x*g x ∂μ))| ≤ K*E + 3*K*R*D := by
  let A (u : X → ℝ) := ∫ x, h x*u x ∂μ
  let W (u : X → ℝ) := ∫ x, w x*u x ∂μ
  let F₂ := fun x => f x^2
  let G₂ := fun x => g x^2
  change |(A f + (1/2)*A F₂ - A f*W f) - (A g + A q + (1/2)*A G₂ - A g*W g)| ≤ _
  have ia := pair_integrable hh hf hfb
  have ib := pair_integrable hh hg hgb
  have iq := pair_integrable hh hq hqb
  have iwa := pair_integrable hw hf hfb
  have iwb := pair_integrable hw hg hgb
  have hlin : |A f - (A g+A q)| ≤ K*E := by
    have hi := integral_add ib iq
    rw [show A g + A q = ∫ x, h x*(g x+q x) ∂μ by
      dsimp only [A]
      simp only [mul_add, hi]]
    have hi₂ : Integrable (fun x => h x*(g x+q x)) μ :=
      (ib.add iq).congr (Filter.Eventually.of_forall fun x => (mul_add ..).symm)
    exact pair_sub_bound hh ia hi₂ hE
      (fun x => by rw [← sub_sub]; exact he x) hk
  have pow_bound {u : X → ℝ} (hu : ∀ x, |u x| ≤ R) (x : X) : |u x ^ 2| ≤ R^2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (u x)]
    gcongr
    exact hu x
  have hsq : |A F₂-A G₂| ≤ K*(D*(2*R)) := by
    refine pair_sub_bound hh (pair_integrable hh (hf.pow_const 2) (pow_bound hfb))
      (pair_integrable hh (hg.pow_const 2) (pow_bound hgb)) (by positivity) ?_ hk
    intro x
    rw [sq_sub_sq, abs_mul]
    rw [mul_comm D]
    exact mul_le_mul ((abs_add_le (f x) (g x)).trans (by linarith only [hfb x, hgb x]))
      (hfg x) (abs_nonneg _) (by positivity)
  have hp₁ : |(A f-A g)*W f| ≤ (K*D)*R := by
    rw [abs_mul]
    exact mul_le_mul (pair_sub_bound hh ia ib hD hfg hk)
      (by simpa only [one_mul] using pair_bound hw hR hfb hwk) (abs_nonneg _) (mul_nonneg hK hD)
  have hp₂ : |A g*(W f-W g)| ≤ (K*R)*D := by
    rw [abs_mul]
    exact mul_le_mul (pair_bound hh hR hgb hk)
      (by simpa only [one_mul] using pair_sub_bound hw iwa iwb hD hfg hwk)
      (abs_nonneg _) (mul_nonneg hK hR)
  have hp : |A f*W f - A g*W g| ≤ (K*D)*R + (K*R)*D := by
    rw [show A f*W f - A g*W g = (A f-A g)*W f + A g*(W f-W g) by ring]
    exact (abs_add_le ..).trans (add_le_add hp₁ hp₂)
  rw [show A f + 1/2*A F₂ - A f*W f - (A g+A q + 1/2*A G₂ - A g*W g) =
    (A f-(A g+A q)) + (1/2)*(A F₂-A G₂) - (A f*W f-A g*W g) by ring,
    sub_eq_add_neg]
  refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
  rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  nlinarith only [hlin, hsq, hp]

end KPZ.NormalizedTest
