module

public import SigmaModel.Statements.Point.Heat

/-!
# PointQuadraticAverage (L7712–L7721)

The finite-average identity and the two-point identity. Adapted from this repository's
earlier development.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel

universe u

private theorem quadraticAverage : PointQuadraticAverage.Stmt.{u} := by
  classical
  intro V I _ E _ _ A x y hx hy X W hsym hdiag U
  have hA : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 ⟨x, hx⟩
  have hsum : ∀ i, ∑ v ∈ A, X v i = ((A.card : ℝ) : ℂ) • U i := by
    intro i
    simp only [U, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hA.ne', Complex.ofReal_one, one_smul]
  have hexp : ∀ a b : E, (⟪a - b, W (a - b)⟫_ℂ).re =
      (⟪a, W a⟫_ℂ).re - (⟪a, W b⟫_ℂ).re - (⟪b, W a⟫_ℂ).re + (⟪b, W b⟫_ℂ).re := by
    intro a b
    simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re]
    ring
  constructor
  · have hcross₁ : ∀ i, ∑ v ∈ A, (⟪X v i, W (U i)⟫_ℂ).re = A.card * (⟪U i, W (U i)⟫_ℂ).re := by
      intro i
      rw [← Complex.re_sum, ← sum_inner, hsum, inner_smul_left, Complex.conj_ofReal,
        Complex.re_ofReal_mul]
    have hcross₂ : ∀ i, ∑ v ∈ A, (⟪U i, W (X v i)⟫_ℂ).re = A.card * (⟪U i, W (U i)⟫_ℂ).re := by
      intro i
      rw [← Complex.re_sum, ← inner_sum, ← map_sum, hsum, map_smul, inner_smul_right,
        Complex.re_ofReal_mul]
    have hdev : ∑ v ∈ A, ∑ i, (⟪X v i - U i, W (X v i - U i)⟫_ℂ).re =
        A.card * (∑ i, (⟪X x i, W (X x i)⟫_ℂ).re) - A.card * ∑ i, (⟪U i, W (U i)⟫_ℂ).re := by
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl hdiag]
      rw [Finset.sum_comm (s := A) (f := fun v i => (⟪X v i, W (U i)⟫_ℂ).re),
        Finset.sum_comm (s := A) (f := fun v i => (⟪U i, W (X v i)⟫_ℂ).re)]
      simp only [hcross₁, hcross₂, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hdev, ← mul_sub, mul_div_cancel_left₀ _ hA.ne']
    ring
  · have : ∑ i, (⟪X x i - X y i, W (X x i - X y i)⟫_ℂ).re =
        2 * (∑ i, (⟪X x i, W (X x i)⟫_ℂ).re) - 2 * ∑ i, (⟪X x i, W (X y i)⟫_ℂ).re := by
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hdiag y hy, Finset.sum_congr rfl fun i _ => hsym (X y i) (X x i)]
      ring
    rw [this]
    ring

theorem PointQuadraticAverage.proof : PointQuadraticAverage.Stmt := quadraticAverage

end SigmaModel
