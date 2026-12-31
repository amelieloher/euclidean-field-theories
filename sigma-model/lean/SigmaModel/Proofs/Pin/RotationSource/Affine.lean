module

public import SigmaModel.Proofs.Pin.RotationSource.Polynomial
public import SigmaModel.Proofs.Pin.RotationSource.Algebra

/-! First-order polynomial models for sums and products in the rotation sources,
L4425–L4428 and L4495–L4502. -/

@[expose] public section

namespace SigmaModel.PinRotationSource

open MvPolynomial LiftFlat

noncomputable section

/-- A constant term and the polynomial multiplying the noise. -/
structure AffineModel (I : Type*) where
  constTerm : ℝ
  linear : MvPolynomial I ℝ
  degree : linear.totalDegree ≤ 1

namespace AffineModel

variable {I : Type*}

def eval (A : AffineModel I) (g : ℝ) (z : I → ℝ) : ℝ :=
  A.constTerm + g * A.linear.eval z

def budget (A : AffineModel I) (w : I → ℝ) : ℝ :=
  |A.constTerm| + liftPolyNorm w A.linear

def mul (A B : AffineModel I) : AffineModel I where
  constTerm := A.constTerm * B.constTerm
  linear := C A.constTerm * B.linear + C B.constTerm * A.linear
  degree := (totalDegree_add _ _).trans (max_le
    ((degree_C_mul_le _ _).trans B.degree) ((degree_C_mul_le _ _).trans A.degree))

def scale (c : ℝ) (A : AffineModel I) : AffineModel I where
  constTerm := c * A.constTerm
  linear := C c * A.linear
  degree := (degree_C_mul_le _ _).trans A.degree

def sum {J : Type*} (s : Finset J) (A : J → AffineModel I) : AffineModel I where
  constTerm := ∑ j ∈ s, (A j).constTerm
  linear := ∑ j ∈ s, (A j).linear
  degree := degree_sum_le _ _ _ (fun j _ => (A j).degree)

theorem nonneg (A : AffineModel I) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ A.budget w := add_nonneg (abs_nonneg _) (polyNorm_nonneg w hw _)

theorem const_le (A : AffineModel I) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    |A.constTerm| ≤ A.budget w := le_add_of_nonneg_right (polyNorm_nonneg w hw _)

theorem linear_le (A : AffineModel I) (w : I → ℝ) :
    liftPolyNorm w A.linear ≤ A.budget w := le_add_of_nonneg_left (abs_nonneg _)

theorem budget_mono (A : AffineModel I) {w W : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i ≤ W i) : A.budget w ≤ A.budget W :=
  add_le_add_right (polyNorm_mono hw h _) _

theorem mul_budget (A B : AffineModel I) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (A.mul B).budget w ≤ A.budget w * B.budget w := by
  unfold budget mul
  rw [abs_mul]
  have h := (polyNorm_add w hw _ _).trans (add_le_add
    (polyNorm_C_mul_le w hw A.constTerm B.linear)
    (polyNorm_C_mul_le w hw B.constTerm A.linear))
  have hn := mul_nonneg (polyNorm_nonneg w hw A.linear) (polyNorm_nonneg w hw B.linear)
  nlinarith

theorem scale_budget (A : AffineModel I) (c : ℝ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (A.scale c).budget w ≤ |c| * A.budget w := by
  unfold budget scale
  rw [abs_mul, mul_add]
  exact add_le_add_right (polyNorm_C_mul_le w hw c A.linear) _

theorem sum_budget {J : Type*} (s : Finset J) (A : J → AffineModel I)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (sum s A).budget w ≤ ∑ j ∈ s, (A j).budget w := by
  unfold budget sum
  rw [Finset.sum_add_distrib]
  exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (polyNorm_sum w hw _ _)

theorem sum_eval {J : Type*} (s : Finset J) (A : J → AffineModel I)
    (g : ℝ) (z : I → ℝ) :
    (sum s A).eval g z = ∑ j ∈ s, (A j).eval g z := by
  simp [eval, sum, Finset.sum_add_distrib, Finset.mul_sum]

theorem scale_eval (c : ℝ) (A : AffineModel I) (g : ℝ) (z : I → ℝ) :
    (A.scale c).eval g z = c * A.eval g z := by
  simp [eval, scale]
  ring

theorem mul_error (A B : AffineModel I) (g T a b : ℝ) (z : I → ℝ)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hT : 0 ≤ T)
    (ha : |a - A.eval g z| ≤ T * g^2) (hb : |b - B.eval g z| ≤ T * g^2)
    (hA : |A.constTerm| ≤ T) (hB : |A.linear.eval z| ≤ T)
    (hC : |B.constTerm| ≤ T) (hD : |B.linear.eval z| ≤ T) :
    |a * b - (A.mul B).eval g z| ≤ 6 * T^2 * g^2 := by
  simpa [eval, mul, mul_comm B.constTerm] using
    mul_affine_error hg hg1 hT ha hb hA hB hC hD

theorem sum_error {J : Type*} (s : Finset J) (A : J → AffineModel I)
    (g : ℝ) (z : I → ℝ) (f : J → ℝ) (T : J → ℝ)
    (h : ∀ j ∈ s, |f j - (A j).eval g z| ≤ T j) :
    |(∑ j ∈ s, f j) - (sum s A).eval g z| ≤ ∑ j ∈ s, T j := by
  rw [sum_eval, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

def add (A B : AffineModel I) : AffineModel I where
  constTerm := A.constTerm+B.constTerm
  linear := A.linear+B.linear
  degree := (totalDegree_add _ _).trans (max_le A.degree B.degree)

theorem add_budget (A B : AffineModel I) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (A.add B).budget w ≤ A.budget w + B.budget w := by
  unfold budget add
  have h := add_le_add (abs_add_le A.constTerm B.constTerm) (polyNorm_add w hw A.linear B.linear)
  linarith only [h]

theorem add_eval (A B : AffineModel I) (g : ℝ) (z : I → ℝ) :
    (A.add B).eval g z = A.eval g z + B.eval g z := by
  simp [eval,add]
  ring

theorem add_error (A B : AffineModel I) (g : ℝ) (z : I → ℝ) (f h U V : ℝ)
    (hf : |f - A.eval g z| ≤ U) (hh : |h - B.eval g z| ≤ V) :
    |f+h - (A.add B).eval g z| ≤ U+V := by
  rw [add_eval, show f+h - (A.eval g z+B.eval g z) =
    (f-A.eval g z)+(h-B.eval g z) by ring]
  exact (abs_add_le _ _).trans (add_le_add hf hh)

theorem scale_error (A : AffineModel I) (c g : ℝ) (z : I → ℝ) (f U : ℝ)
    (hf : |f - A.eval g z| ≤ U) :
    |c*f - (A.scale c).eval g z| ≤ |c| * U := by
  rw [scale_eval, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

end AffineModel

end

end SigmaModel.PinRotationSource
