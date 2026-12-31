module

public import KPZ.Proofs.Sec05.Gauss.Calculus

/-!
Differentiating a product of positive factors gives the annular errors and the
mixed-contact errors of Step 1 of Lemma 5.5.
-/

open Filter Laplacian
open scoped RealInnerProductSpace ContDiff

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [DecidableEq I]

/-- First derivative of a finite product, expressed by the Euclidean gradient. -/
public theorem gauss_gradient_prod (S : Finset I) (H : I → E → ℝ) (x : E)
    (hH : ∀ i ∈ S, DifferentiableAt ℝ (H i) x) :
    gradient (fun y => ∏ i ∈ S, H i y) x =
      ∑ i ∈ S, (∏ j ∈ S.erase i, H j x) • gradient (H i) x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [toDual_gradient, map_sum, map_smul]
  exact fderiv_finsetProd hH

omit [FiniteDimensional ℝ E] [DecidableEq I] in
private theorem gauss_divergence_sum (S : Finset I) (B : I → E → E) (x : E)
    (hB : ∀ i ∈ S, DifferentiableAt ℝ (B i) x) :
    gaussDivergence (fun y => ∑ i ∈ S, B i y) x = ∑ i ∈ S, gaussDivergence (B i) x := by
  unfold gaussDivergence
  rw [fderiv_fun_sum hB, ContinuousLinearMap.toLinearMap_sum, map_sum]

/-- The diagonal and mixed contributions of the product Laplacian. -/
public theorem gauss_laplacian_prod (S : Finset I) (H : I → E → ℝ) (x : E)
    (hH : ∀ i, ContDiff ℝ 2 (H i)) :
    Δ (fun y => ∏ i ∈ S, H i y) x =
      ∑ i ∈ S, ((∏ j ∈ S.erase i, H j x) * Δ (H i) x +
        ∑ j ∈ S.erase i, (∏ k ∈ (S.erase i).erase j, H k x) *
          inner ℝ (gradient (H j) x) (gradient (H i) x)) := by
  have hd (i : I) := (hH i).differentiable (by norm_num)
  have hg (i : I) := (gauss_contDiff_gradient (hH i)).differentiable one_ne_zero
  have hS (T : Finset I) : ContDiff ℝ 2 (fun y => ∏ i ∈ T, H i y) :=
    contDiff_prod fun i _ => hH i
  have hprod (T : Finset I) : Differentiable ℝ (fun y => ∏ i ∈ T, H i y) :=
    (hS T).differentiable (by norm_num)
  let B (i : I) (y : E) := (∏ j ∈ S.erase i, H j y) • gradient (H i) y
  have hB (i : I) (z : E) : DifferentiableAt ℝ (B i) z :=
    ((hprod (S.erase i)) z).smul (hg i z)
  have he : gradient (fun y => ∏ i ∈ S, H i y) = fun y => ∑ i ∈ S, B i y :=
    funext fun y => gauss_gradient_prod S H y (fun i _ => hd i y)
  rw [gauss_laplacian_eq_divergence (hS S), he, gauss_divergence_sum S B x (fun i _ => hB i x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold B
  rw [gauss_divergence_smul (hg i x) (hprod (S.erase i) x),
    ← gauss_laplacian_eq_divergence (hH i), ← inner_gradient_left,
    gauss_gradient_prod _ _ _ (fun j _ => hd j x), sum_inner]
  simp only [real_inner_smul_left]

/-- Relative Laplacian residual of the finite product. The second term involves
ordered distinct pairs of factors. -/
public theorem gauss_product_residual_bound (S : Finset I) (H V : I → E → ℝ)
    (T : I → ℝ) (x : E) {a b : ℝ} (hb : 0 ≤ b)
    (hH : ∀ i, ContDiff ℝ 2 (H i)) (hpos : ∀ i, 0 ≤ H i x) (hT : ∀ i, 0 ≤ T i)
    (hres : ∀ i, |Δ (H i) x + 2 * V i x * H i x| ≤ a * H i x)
    (hgrad : ∀ i, ‖gradient (H i) x‖ ≤ b * T i * H i x) :
    |Δ (fun y => ∏ i ∈ S, H i y) x + 2 * (∑ i ∈ S, V i x) * (∏ i ∈ S, H i x)| ≤
      ((S.card : ℝ) * a + b ^ 2 * ∑ i ∈ S, ∑ j ∈ S.erase i, T i * T j) *
        (∏ i ∈ S, H i x) := by
  let M := ∏ i ∈ S, H i x
  let P (i : I) := ∏ j ∈ S.erase i, H j x
  let R (i j : I) := ∏ k ∈ (S.erase i).erase j, H k x
  have hM (i : I) (hi : i ∈ S) : H i x * P i = M := S.mul_prod_erase (fun j => H j x) hi
  have hP (i j : I) (hj : j ∈ S.erase i) : H j x * R i j = P i :=
    (S.erase i).mul_prod_erase (fun k => H k x) hj
  have hPP (i : I) : 0 ≤ P i := Finset.prod_nonneg fun j _ => hpos j
  have hR (i j : I) : 0 ≤ R i j := Finset.prod_nonneg fun k _ => hpos k
  have he :
      Δ (fun y => ∏ i ∈ S, H i y) x + 2 * (∑ i ∈ S, V i x) * M =
        ∑ i ∈ S, (P i * (Δ (H i) x + 2 * V i x * H i x) +
          ∑ j ∈ S.erase i, R i j * inner ℝ (gradient (H j) x) (gradient (H i) x)) := by
    rw [gauss_laplacian_prod S H x hH, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    change (P i * Δ (H i) x + _) + 2 * V i x * M = _
    rw [← hM i hi]
    ring
  change |Δ (fun y => ∏ i ∈ S, H i y) x + 2 * (∑ i ∈ S, V i x) * M| ≤ _ * M
  rw [he]
  have hdiag (i : I) (hi : i ∈ S) :
      |P i * (Δ (H i) x + 2 * V i x * H i x)| ≤ a * M := by
    rw [abs_mul, abs_of_nonneg (hPP i), ← hM i hi]
    calc
      _ ≤ P i * (a * H i x) := mul_le_mul_of_nonneg_left (hres i) (hPP i)
      _ = _ := by ring
  have hcross (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S.erase i) :
      |R i j * inner ℝ (gradient (H j) x) (gradient (H i) x)| ≤ b ^ 2 * (T i * T j) * M := by
    rw [abs_mul, abs_of_nonneg (hR i j)]
    have H' := (abs_real_inner_le_norm (gradient (H j) x) (gradient (H i) x)).trans
      (mul_le_mul (hgrad j) (hgrad i) (norm_nonneg _) (mul_nonneg (mul_nonneg hb (hT j)) (hpos j)))
    calc
      _ ≤ R i j * ((b * T j * H j x) * (b * T i * H i x)) :=
        mul_le_mul_of_nonneg_left H' (hR i j)
      _ = b ^ 2 * (T i * T j) * (H i x * (H j x * R i j)) := by ring
      _ = _ := by rw [hP i j hj, hM i hi]
  calc
    _ ≤ ∑ i ∈ S, (a * M + ∑ j ∈ S.erase i, b ^ 2 * (T i * T j) * M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      exact (abs_add_le ..).trans (add_le_add (hdiag i hi)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hcross i hi))))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
        ← Finset.mul_sum, add_mul, mul_assoc]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      ring

end KPZ
