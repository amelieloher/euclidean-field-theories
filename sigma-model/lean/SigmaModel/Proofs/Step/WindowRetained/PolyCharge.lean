module

public import SigmaModel.Proofs.Exp.PolynomialTerms.Coefficients

/-! The affine-subtraction coefficient is controlled by the same absolute template
charge as the polynomial product, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset ExpPolynomialTerms

theorem displacement_product_one_le {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    1 ≤ displacementProduct r := by
  unfold displacementProduct
  have h₁ (i : Fin h) : 1 ≤ (1 + √(sqNorm (r i).1)) * (1 + √(sqNorm (r i).2)) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sqNorm (r i).1)])
      (by linarith [Real.sqrt_nonneg (sqNorm (r i).2)])
  simpa only [prod_const_one] using
    prod_le_prod₀ (s := univ) (f := fun _ => 1) (fun _ _ => zero_le_one) (fun i _ => h₁ i)

theorem template_disp_budget {h : ℕ} (hh : h ≤ 3) (r : Fin h → Site 0 0 × Site 0 0) :
    1 + ∑ i, |dispInner (r i).1 (r i).2| ≤ 7 * displacementProduct r := by
  let f (i : Fin h) := (1 + √(sqNorm (r i).1)) * (1 + √(sqNorm (r i).2))
  have hf (i : Fin h) : 1 ≤ f i := one_le_mul_of_one_le_of_one_le
    (by linarith [Real.sqrt_nonneg (sqNorm (r i).1)])
    (by linarith [Real.sqrt_nonneg (sqNorm (r i).2)])
  have hD : 1 ≤ displacementProduct r := displacement_product_one_le r
  have hterm (i : Fin h) : |dispInner (r i).1 (r i).2| ≤ 2 * displacementProduct r := by
    have hi : f i ≤ displacementProduct r := by
      unfold displacementProduct
      have he : 1 ≤ ∏ j ∈ (univ : Finset (Fin h)).erase i, f j := by
        have h := prod_le_prod₀ (s := (univ : Finset (Fin h)).erase i)
          (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun j _ => hf j)
        simpa using h
      change f i ≤ ∏ j, f j
      rw [← mul_prod_erase univ f (mem_univ i)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hf i)) he
    exact ((dispInner_le (r i).1 (r i).2).trans_eq (by dsimp [f]; ring)).trans
      (mul_le_mul_of_nonneg_left hi (by norm_num))
  calc
    _ ≤ 1 + ∑ _ : Fin h, 2 * displacementProduct r :=
      add_le_add (le_refl 1) (sum_le_sum fun i _ => hterm i)
    _ = 1 + (h : ℝ) * (2 * displacementProduct r) := by simp
    _ ≤ _ := by
      have hc : (h : ℝ) ≤ 3 := by exact_mod_cast hh
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ displacementProduct r by linarith)]

end SigmaModel.WindowRetained
