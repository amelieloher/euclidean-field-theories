module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fubini for the site-reflection factorization

With the spins on the plane fixed, both open halves are integrated against
the same Boltzmann factor. The reflected product has a nonnegative plane
integral by Fubini (paper, line 3151).
-/

open MeasureTheory

namespace Phi44.Proofs.Poisson

private theorem factor_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℝ} (hi : Integrable (fun p : X × X => f p.1 * f p.2) (μ.prod μ)) :
    Integrable f μ := by
  by_cases hz : f =ᵐ[μ] 0
  · exact (integrable_zero X ℝ μ).congr hz.symm
  have hex : ∃ y, Integrable (fun x => f x * f y) μ ∧ f y ≠ 0 := by
    by_contra hn
    apply hz
    filter_upwards [hi.prod_left_ae] with y hy
    exact not_ne_iff.mp fun h => hn ⟨y, hy, h⟩
  obtain ⟨y, hy, hn⟩ := hex
  refine (hy.mul_const (f y)⁻¹).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]

/-- A product of the same conditional observable in two independent copies
has nonnegative integral. The integrability premise applies to the actual
joint observable, including both weights. -/
public theorem integral_reflected_product_nonneg
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (ν : Measure Z) (μ : Measure X) [SFinite ν] [SFinite μ]
    (f : Z → X → ℝ)
    (hi : Integrable (fun p : Z × (X × X) => f p.1 p.2.1 * f p.1 p.2.2)
      (ν.prod (μ.prod μ))) :
    0 ≤ ∫ p : Z × (X × X), f p.1 p.2.1 * f p.1 p.2.2 ∂ν.prod (μ.prod μ) := by
  rw [integral_prod _ hi]
  apply integral_nonneg_of_ae
  filter_upwards [hi.prod_right_ae] with z hz
  have hf : Integrable (f z) μ := factor_integrable hz
  rw [integral_prod _ (hf.mul_prod hf)]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]
  exact mul_self_nonneg _

end Phi44.Proofs.Poisson
