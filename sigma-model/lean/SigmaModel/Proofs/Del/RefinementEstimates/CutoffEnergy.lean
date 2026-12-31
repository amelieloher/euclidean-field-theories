module

public import SigmaModel.Statements.Del.RefinementPieces

/-!
# DelRefinementEstimates: Caccioppoli estimate for a first difference
A discrete integration by parts gives the local second-difference estimate of
P2:L4450–4458 using a Lipschitz cutoff.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact
open scoped Matrix

private theorem sum_translate {X : Type*} [Fintype X] [AddCommGroup X]
    (u : X → ℝ) (s : X) : ∑ x, u (x+s) = ∑ x, u x :=
  Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

/-- Multiplication by a cutoff costs the squared cutoff differences in a symmetric form. -/
theorem cutoff_form_le {X : Type*} [Fintype X] (K : Matrix X X ℝ) (hK : K.transpose = K)
    (u χ : X → ℝ) :
    quadratic K (fun x => χ x * u x) ≤
      (∑ x, χ x^2 * u x * (K *ᵥ u) x) +
        (∑ x, ∑ y, |K x y| * (χ x-χ y)^2 * |u x| * |u y|)/2 := by
  have hsym (x y : X) : K x y = K y x := (congrFun (congrFun hK y) x)
  have hs : (∑ x, ∑ y, χ x^2 * u x * K x y * u y) =
      ∑ x, ∑ y, χ y^2 * u x * K x y * u y := by
    nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym x y]
    ring
  have hpoly : 2*quadratic K (fun x => χ x*u x) +
      (∑ x, ∑ y, K x y*(χ x-χ y)^2*u x*u y) =
      (∑ x, ∑ y, χ x^2*u x*K x y*u y) +
        (∑ x, ∑ y, χ y^2*u x*K x y*u y) := by
    simp only [quadratic, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [← hs] at hpoly
  have hs' : (∑ x, χ x^2*u x*(K *ᵥ u) x) = ∑ x, ∑ y, χ x^2*u x*K x y*u y := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have he : quadratic K (fun x => χ x * u x) =
      (∑ x, χ x^2 * u x * (K *ᵥ u) x) -
        (∑ x, ∑ y, K x y*(χ x-χ y)^2*u x*u y)/2 := by linarith only [hpoly, hs']
  rw [he]
  have h := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset X)) =>
    Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset X)) =>
      show -(K x y*(χ x-χ y)^2*u x*u y) ≤ |K x y| * (χ x-χ y)^2 * |u x| * |u y| by
        calc
          _ ≤ |K x y*(χ x-χ y)^2*u x*u y| := neg_le_abs _
          _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ x-χ y))]
  simp only [Finset.sum_neg_distrib] at h
  linarith

private theorem convolution_diff {X : Type*} [Fintype X] [AddCommGroup X]
    (K : Matrix X X ℝ) (hK : ∀ x y s, K (x+s) (y+s) = K x y)
    (u : X → ℝ) (s x : X) :
    (K *ᵥ fun y => u (y+s)-u y) x = (K *ᵥ u) (x+s)-(K *ᵥ u) x := by
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [← sum_translate (fun y => K (x+s) y * u y) s]
  exact Finset.sum_congr rfl fun y _ => by rw [hK]

private theorem test_shift {X : Type*} [Fintype X] [AddCommGroup X]
    (f F : X → ℝ) (s : X) :
    (∑ x, f x*(F (x+s)-F x)) = ∑ x, (f (x-s)-f x)*F x := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [← sum_translate (fun x => f (x-s)*F x) s]
  simp only [add_sub_cancel_right]

/-- Local energy estimate for the cutoff of a first difference, with its commutator
and the residual of the original field isolated. -/
theorem localized_first_difference {R : ℕ} [NeZero R]
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : K.transpose = K)
    (htr : ∀ x y s, K (x+s) (y+s) = K x y)
    {c : ℝ} (hco : ∀ f, c * dirichlet f ≤ quadratic K f)
    (u χ : Site R R → ℝ) (a : Fin 2) :
    let v := fun x => u (x+step R R a)-u x
    let F := K *ᵥ u
    c*dirichlet (fun x => χ x*v x) ≤
      (∑ x, (χ (x-step R R a)^2 * v (x-step R R a) - χ x^2*v x)*F x) +
      (∑ x, ∑ y, |K x y| * (χ x-χ y)^2 * |v x| * |v y|)/2 := by
  dsimp only
  apply (hco _).trans
  have h := cutoff_form_le K hK (fun x => u (x+step R R a)-u x) χ
  simp_rw [convolution_diff K htr] at h
  rw [← test_shift (fun x => χ x ^ 2*(u (x+step R R a)-u x)) (K *ᵥ u) (step R R a)]
  exact h

private theorem young_real (x y : ℝ) {c : ℝ} (hc : 0 < c) :
    x*y ≤ (c*x^2+y^2/c)/2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply (le_of_mul_le_mul_right _ hc)
  calc
    (x*y*2)*c ≤ (c*x^2)*c+y^2 := by nlinarith only [sq_nonneg (c*x-y)]
    _ = _ := by field_simp

/-- Bound the integrated residual using the Dirichlet energy and the local counting norm. -/
theorem shifted_test_bound {R : ℕ} [NeZero R] (B : Finset (Site R R))
    (v χ F : Site R R → ℝ) (a : Fin 2) {c d ℓ : ℝ} (hc : 0 < c)
    (hℓ : 0 ≤ ℓ) (hv : ∀ x, |v x| ≤ d)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχs : ∀ x, |χ (x-step R R a)-χ x| ≤ ℓ)
    (hχB : ∀ x ∉ B, χ x = 0 ∧ χ (x-step R R a) = 0) :
    (∑ x, (χ (x-step R R a)^2 * v (x-step R R a) - χ x^2*v x)*F x) ≤
      c/2*dirichlet (fun x => χ x*v x) +
        (1/(2*c)+1/2)*(∑ x ∈ B, F x^2) + (B.card : ℝ)*(ℓ*d)^2/2 := by
  let s := step R R a
  let w := fun x => χ x*v x
  have hw (x) : |w x| ≤ d := by
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg (hχ x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ x).2).trans (hv x)
  have hpoint (x : Site R R) :
      (χ (x-s)^2*v (x-s)-χ x^2*v x)*F x ≤
        c/2*(w (x-s)-w x)^2+(1/(2*c)+1/2)*F x^2+(ℓ*d)^2/2 := by
    have h1 := young_real (w (x-s)-w x) (χ (x-s)*F x) hc
    have h2 := young_real ((χ (x-s)-χ x)*w x) (F x) (c := 1) (by norm_num)
    have hχF : (χ (x-s)*F x)^2 ≤ F x^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ _).1 (hχ _).2)
    have hχw : ((χ (x-s)-χ x)*w x)^2 ≤ (ℓ*d)^2 := by
      rw [← sq_abs (((χ (x-s)-χ x)*w x)), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hχs x) (hw x) (abs_nonneg _) hℓ) _
    have hh : (χ (x-s)^2*v (x-s)-χ x^2*v x)*F x =
        (w (x-s)-w x)*(χ (x-s)*F x)+((χ (x-s)-χ x)*w x)*F x := by
      dsimp only [w]
      ring
    rw [hh]
    have h3 := div_le_div_of_nonneg_right hχF hc.le
    have h4 : (1/(2*c)+1/2)*F x^2 = (F x^2/c+F x^2)/2 := by field_simp
    rw [h4]
    linarith only [h1, h2, h3, hχw]
  have hD : ∑ x ∈ B, (w (x-s)-w x)^2 ≤ dirichlet w := by
    calc
      _ ≤ ∑ x, (w (x-s)-w x)^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = ∑ x, (w (x+s)-w x)^2 := by
        rw [← sum_translate (fun x => (w (x-s)-w x)^2) s]
        apply Finset.sum_congr rfl
        intro x _
        rw [add_sub_cancel_right]
        ring
      _ ≤ _ := by
        unfold dirichlet
        conv_rhs => rw [Fintype.sum_prod_type]
        simp only [Bond.tip]
        exact Finset.sum_le_sum fun x _ =>
          Finset.single_le_sum (fun b _ => sq_nonneg (w (x+step R R b)-w x))
            (Finset.mem_univ a)
  rw [← Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => by
    obtain ⟨h₀, h₁⟩ := hχB x hx
    simp [h₀, h₁])]
  refine (Finset.sum_le_sum fun x _ => hpoint x).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hD' := mul_le_mul_of_nonneg_left hD (show 0 ≤ c/2 by positivity)
  linarith only [hD']

end SigmaModel.DelRefinementEstimates


