module

public import SigmaModel.Proofs.Bg.Oper.Reflection.Coupling
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating the reflection form over the fixed rows

The common rows are held fixed in the product integral at L6599. At a bond
cut the set of fixed sites is empty, and the product over that set has mass one.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.TorusReflectionProof

open ReflectionPositivity

theorem integral_coupled_sections {P X ι : Type*} [MeasurableSpace P] [MeasurableSpace X]
    [Fintype ι] (ν : Measure P) (μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (B : X → EuclideanSpace ℝ ι) (hB : Measurable B) (R : ℝ) (hR : ∀ x, ‖B x‖ ≤ R)
    (f : P × X → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    let a := ∫ p : P × (X × X),
      star (f (p.1, p.2.1)) * f (p.1, p.2.2) * (Real.exp ⟪B p.2.1, B p.2.2⟫_ℝ : ℂ)
      ∂ν.prod (μ.prod μ)
    0 ≤ a.re ∧ a.im = 0 := by
  let g (p : P × (X × X)) :=
    star (f (p.1, p.2.1)) * f (p.1, p.2.2) * (Real.exp ⟪B p.2.1, B p.2.2⟫_ℝ : ℂ)
  have hgm : Measurable g := by
    have hl : Measurable (fun p : P × (X × X) => f (p.1, p.2.1)) :=
      hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hr : Measurable (fun p : P × (X × X) => f (p.1, p.2.2)) :=
      hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hinner : Measurable (fun p : P × (X × X) => ⟪B p.2.1, B p.2.2⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((hB.comp (measurable_fst.comp measurable_snd)).prodMk
          (hB.comp (measurable_snd.comp measurable_snd)))
    exact ((Complex.continuous_conj.measurable.comp hl).mul hr).mul
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hinner))
  have hgi : Integrable g (ν.prod (μ.prod μ)) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (C * C * Real.exp (R ^ 2))
      (.of_forall fun p => ?_)
    simp only [g, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have hi : ⟪B p.2.1, B p.2.2⟫_ℝ ≤ R ^ 2 :=
      (real_inner_le_norm _ _).trans (by
        rw [sq]
        exact mul_le_mul (hR _) (hR _) (norm_nonneg _)
          ((norm_nonneg _).trans (hR p.2.1)))
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr hi) (Real.exp_pos _).le (mul_self_nonneg _)
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _)
      ((norm_nonneg _).trans (hC (p.1, p.2.1)))
  change 0 ≤ (∫ p, g p ∂ν.prod (μ.prod μ)).re ∧ (∫ p, g p ∂ν.prod (μ.prod μ)).im = 0
  rw [integral_prod g hgi]
  have hpart (p : P) :
      0 ≤ (∫ x, g (p, x) ∂μ.prod μ).re ∧ (∫ x, g (p, x) ∂μ.prod μ).im = 0 := by
    have hp : Measurable (fun x => f (p, x)) := hf.comp (measurable_const.prodMk measurable_id)
    have h := ReflectionCoupling.proof X ι μ B R hB hR
      (fun x => f (p, x)) (fun x => f (p, x)) C hp hp
      (fun x => ⟨hC (p, x), hC (p, x)⟩)
    exact ⟨h.1, h.2.1⟩
  have hre := integral_re hgi.integral_prod_left
  have him := integral_im hgi.integral_prod_left
  rw [← (show (∫ p, (∫ x, g (p, x) ∂μ.prod μ).re ∂ν) =
    (∫ p, ∫ x, g (p, x) ∂μ.prod μ ∂ν).re from hre),
    ← (show (∫ p, (∫ x, g (p, x) ∂μ.prod μ).im ∂ν) =
      (∫ p, ∫ x, g (p, x) ∂μ.prod μ ∂ν).im from him)]
  exact ⟨integral_nonneg (fun p => (hpart p).1), by simp [(hpart _).2]⟩

end SigmaModel.Bg.TorusReflectionProof
