module

public import Mathlib.Analysis.Matrix.Order
public import SigmaModel.Proofs.Stiff.RegularChartIdentity.Gauss

/-!
# The algebra of the formal change for `RegularChartIdentity` (P2:L2728–2735)

The change `u = y + β (t) w` with `β = 1 + t (g₁ - r/2 - p/2) + t² (…)`, where `r = |y|²`,
`p = ⟨w, y⟩` and `q = |w|²` at each site, turns the densities of the Gaussian and the area terms
of one chart into those of the other. These are the two polynomial identities needed for
`gaussianTerms_change`; they hold for any numbers `g₁, g₂`.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix Kronecker

namespace SigmaModel.RegularChartIdentity

/-! ## The matrices on all components -/

section Block

variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The same matrix on every component. -/
def block (d : ℕ) (A : Matrix X X ℝ) : Matrix (X × Fin d) (X × Fin d) ℝ :=
  A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

omit [Fintype X] [DecidableEq X] in
theorem block_apply (A : Matrix X X ℝ) (c c' : X × Fin d) :
    block d A c c' = if c.2 = c'.2 then A c.1 c'.1 else 0 := by
  simp [block, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq X] in
theorem block_sum (A : Matrix X X ℝ) (c : X × Fin d) (f : X × Fin d → ℝ) :
    ∑ c', block d A c c' * f c' = ∑ x, A c.1 x * f (x, c.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [block_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A positive quadratic form gives the inverse on every component and its positivity. -/
theorem block_inverse {A : Matrix X X ℝ} (hsym : Aᵀ = A)
    (hpos : ∀ f : X → ℝ, f ≠ 0 → 0 < f ⬝ᵥ (A *ᵥ f)) :
    block d A * block d A⁻¹ = 1 ∧ (block d A⁻¹).PosSemidef ∧ A * A⁻¹ = 1 := by
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun f hf => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hsym]
    · rw [star_trivial]
      exact hpos f hf
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit)
  refine ⟨?_, hA.inv.posSemidef.kronecker Matrix.PosSemidef.one, h1⟩
  rw [block, block, ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.one_kronecker_one]

end Block

/-! ## The polynomials -/

section Change

variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ} (w : X → Fin d → ℝ) (g₁ g₂ : X → ℝ)

/-- `|y_x|²`. -/
noncomputable def rpoly (x : X) : MvPolynomial (X × Fin d) ℝ := ∑ j, MvPolynomial.X (x, j) ^ 2

/-- `⟨w_x, y_x⟩`. -/
noncomputable def ppoly (x : X) : MvPolynomial (X × Fin d) ℝ :=
  ∑ j, C (w x j) * MvPolynomial.X (x, j)

/-- `|w_x|²`. -/
def qnum (x : X) : ℝ := ∑ j, w x j ^ 2

/-- `|w_x + y_x|²`. -/
noncomputable def upoly (x : X) : MvPolynomial (X × Fin d) ℝ :=
  ∑ j, (C (w x j) + MvPolynomial.X (x, j)) ^ 2

/-- The first order change of variables. -/
noncomputable def phi (c : X × Fin d) : MvPolynomial (X × Fin d) ℝ :=
  C (w c.1 c.2) * (C (g₁ c.1) - C (1 / 2) * (rpoly c.1 + ppoly w c.1))

/-- The second order change of variables. -/
noncomputable def psi (c : X × Fin d) : MvPolynomial (X × Fin d) ℝ :=
  C (w c.1 c.2) * (C (g₂ c.1) - C (g₁ c.1) * (C (1 / 2) * rpoly c.1 + ppoly w c.1) -
    C (1 / 8) * rpoly c.1 ^ 2 - C (1 / 8) * ppoly w c.1 * C (qnum w c.1))

omit [Fintype X] [DecidableEq X] in
theorem eval_rpoly (z : X × Fin d → ℝ) (x : X) : eval z (rpoly x) = ∑ j, z (x, j) ^ 2 := by
  simp [rpoly]

omit [Fintype X] [DecidableEq X] in
theorem eval_ppoly (z : X × Fin d → ℝ) (x : X) :
    eval z (ppoly w x) = ∑ j, w x j * z (x, j) := by
  simp [ppoly]

omit [Fintype X] [DecidableEq X] in
theorem eval_upoly (z : X × Fin d → ℝ) (x : X) :
    eval z (upoly w x) = ∑ j, (w x j + z (x, j)) ^ 2 := by
  simp [upoly]

omit [Fintype X] in
private theorem pderiv_var (x x' : X) (j k : Fin d) :
    pderiv (x, k) (MvPolynomial.X (x', j) : MvPolynomial (X × Fin d) ℝ) =
      if x' = x then (if j = k then 1 else 0) else 0 := by
  rw [pderiv_X, Pi.single_apply]
  simp only [Prod.mk.injEq, ite_and]

omit [Fintype X] in
private theorem pderiv_rpoly (x x' : X) (k : Fin d) :
    pderiv (x, k) (rpoly x' : MvPolynomial (X × Fin d) ℝ) =
      if x' = x then C 2 * MvPolynomial.X (x', k) else 0 := by
  rw [rpoly, map_sum]
  simp only [pderiv_pow, pderiv_var]
  split_ifs
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [pow_one, Nat.cast_ofNat, map_ofNat]
  · simp

omit [Fintype X] in
private theorem pderiv_ppoly (x x' : X) (k : Fin d) :
    pderiv (x, k) (ppoly w x') = if x' = x then C (w x' k) else 0 := by
  rw [ppoly, map_sum]
  simp only [pderiv_C_mul, pderiv_var]
  split_ifs
  · simp
  · simp

omit [Fintype X] in
private theorem pderiv_upoly (x x' : X) (k : Fin d) :
    pderiv (x, k) (upoly w x') =
      if x' = x then C 2 * (C (w x' k) + MvPolynomial.X (x', k)) else 0 := by
  rw [upoly, map_sum]
  simp only [pderiv_pow, map_add, pderiv_C, zero_add, pderiv_var]
  split_ifs
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [pow_one, Nat.cast_ofNat, map_ofNat]
  · simp

omit [Fintype X] in
private theorem pderiv_phi (x x' : X) (j k : Fin d) :
    pderiv (x, k) (phi w g₁ (x', j)) =
      if x' = x then
        -(C (w x' j) * (MvPolynomial.X (x', k) + C (1 / 2) * C (w x' k))) else 0 := by
  have h2 : (C (1 / 2) : MvPolynomial (X × Fin d) ℝ) * C 2 = 1 := by
    rw [← map_mul]
    norm_num
  simp only [phi, pderiv_C_mul, map_sub, pderiv_C, zero_sub, map_add, pderiv_rpoly,
    pderiv_ppoly]
  split_ifs
  · linear_combination -(C (w x' j) * MvPolynomial.X (x', k)) * h2
  · simp

omit [Fintype X] in
private theorem pderiv_psi (x : X) (k : Fin d) :
    pderiv (x, k) (psi w g₁ g₂ (x, k)) =
      C (w x k) * (-(C (g₁ x) * (MvPolynomial.X (x, k) + C (w x k))) -
        C (1 / 2) * rpoly x * MvPolynomial.X (x, k) - C (1 / 8) * C (w x k) * C (qnum w x)) := by
  have h2 : (C (1 / 2) : MvPolynomial (X × Fin d) ℝ) * C 2 = 1 := by
    rw [← map_mul]
    norm_num
  have h4 : (C (1 / 8) : MvPolynomial (X × Fin d) ℝ) * C 2 * C 2 = C (1 / 2) := by
    rw [← map_mul, ← map_mul]
    norm_num
  have h8 : (C 2 : MvPolynomial (X × Fin d) ℝ) = (2 : ℕ) := by
    rw [map_ofNat]
    rfl
  simp only [psi, map_sub, pderiv_C, zero_sub, map_add, pderiv_rpoly, pderiv_ppoly, pderiv_mul,
    pderiv_pow, ite_true, mul_zero, add_zero, zero_mul, zero_add, Nat.add_one_sub_one, pow_one,
    ← h8]
  linear_combination -(C (w x k) * C (g₁ x) * MvPolynomial.X (x, k)) * h2 -
    (C (w x k) * rpoly x * MvPolynomial.X (x, k)) * h4

variable (A : Matrix X X ℝ) (P₄ P₆ : MvPolynomial (X × Fin d) ℝ)

/-- The first action of the moving chart. -/
noncomputable def movingTwo : MvPolynomial (X × Fin d) ℝ :=
  P₄ + (∑ c, linForm (block d A) c * phi w g₁ c) - ∑ x, C (1 / 2) * rpoly x

/-- The second action of the moving chart. -/
noncomputable def movingFour : MvPolynomial (X × Fin d) ℝ :=
  P₆ + (∑ c, pderiv c P₄ * phi w g₁ c) +
    (∑ c, linForm (block d A) c * psi w g₁ g₂ c) +
    C (1 / 2) * (∑ i, ∑ c, C (block d A c i) * phi w g₁ c * phi w g₁ i) -
    ∑ x, C (1 / 4) * rpoly x ^ 2

/-- The first action of the common chart. -/
noncomputable def commonTwo : MvPolynomial (X × Fin d) ℝ := P₄ - ∑ x, C (1 / 2) * upoly w x

/-- The second action of the common chart. -/
noncomputable def commonFour : MvPolynomial (X × Fin d) ℝ :=
  P₆ - ∑ x, C (1 / 4) * upoly w x ^ 2

private theorem sum_pderiv_commonTwo (c : X × Fin d) :
    pderiv c (commonTwo w P₄) =
      pderiv c P₄ - (C (w c.1 c.2) + MvPolynomial.X c) := by
  obtain ⟨x, k⟩ := c
  have h2 : (C (1 / 2) : MvPolynomial (X × Fin d) ℝ) * C 2 = 1 := by
    rw [← map_mul]
    norm_num
  simp only [commonTwo, map_sub, map_sum, pderiv_C_mul, pderiv_upoly, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← mul_assoc, h2, one_mul]

theorem movingTwo_eq :
    movingTwo w g₁ A P₄ = commonTwo w P₄ + adjoint (block d A) (phi w g₁) := by
  have h2 : (C (1 / 2) : MvPolynomial (X × Fin d) ℝ) * C 2 = 1 := by
    rw [← map_mul]
    norm_num
  have hdiv : ∑ c, pderiv c (phi w g₁ c) =
      ∑ x, (C (1 / 2) * rpoly x - C (1 / 2) * upoly w x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [pderiv_phi, ite_true, rpoly, upoly, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_ofNat] at h2 ⊢
    linear_combination (C (w x j) * MvPolynomial.X (x, j)) * h2
  unfold movingTwo commonTwo adjoint
  rw [Finset.sum_sub_distrib, hdiv, Finset.sum_sub_distrib]
  ring

private theorem trace_phi :
    ∑ i, ∑ c, pderiv c (phi w g₁ i) * pderiv i (phi w g₁ c) =
      ∑ x, (∑ j, C (w x j) * (MvPolynomial.X (x, j) + C (1 / 2) * C (w x j))) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_phi, pderiv_phi, ite_eq_left rfl, ite_eq_left rfl]
    ring
  · intro y _ hy
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pderiv_phi, ite_eq_right (Ne.symm hy), zero_mul]
  · exact fun h => absurd (Finset.mem_univ x) h

omit [Fintype X] in
/-- The pointwise identity behind the second order. -/
private theorem site_identity (x : X) :
    -(C (1 / 4) * rpoly x ^ 2) =
      -(C (1 / 4) * upoly w x ^ 2) -
        (∑ j, (C (w x j) + MvPolynomial.X (x, j)) * phi w g₁ (x, j)) -
        (∑ j, pderiv (x, j) (psi w g₁ g₂ (x, j))) +
        C (1 / 2) *
          (∑ j, C (w x j) * (MvPolynomial.X (x, j) + C (1 / 2) * C (w x j))) ^ 2 := by
  have hq : (C (qnum w x) : MvPolynomial (X × Fin d) ℝ) = ∑ j, C (w x j) ^ 2 := by
    simp only [qnum, map_sum, map_pow]
  have h1 : upoly w x = rpoly x + C 2 * ppoly w x + C (qnum w x) := by
    rw [upoly, rpoly, ppoly, hq, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_ofNat]
    ring
  have h2 : ∑ j, (C (w x j) + MvPolynomial.X (x, j)) * phi w g₁ (x, j) =
      (C (g₁ x) - C (1 / 2) * (rpoly x + ppoly w x)) * (C (qnum w x) + ppoly w x) := by
    rw [hq, ppoly, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [phi, ppoly]
    ring
  have h3 : ∑ j, pderiv (x, j) (psi w g₁ g₂ (x, j)) =
      -(C (g₁ x) * (ppoly w x + C (qnum w x))) - C (1 / 2) * rpoly x * ppoly w x -
        C (1 / 8) * C (qnum w x) * C (qnum w x) := by
    have hterm (j : Fin d) : pderiv (x, j) (psi w g₁ g₂ (x, j)) =
        -(C (g₁ x) * (C (w x j) * MvPolynomial.X (x, j) + C (w x j) ^ 2)) -
          C (1 / 2) * rpoly x * (C (w x j) * MvPolynomial.X (x, j)) -
          C (1 / 8) * C (qnum w x) * C (w x j) ^ 2 := by
      rw [pderiv_psi]
      ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← hq]
    rw [← ppoly]
  have h4 : ∑ j, C (w x j) * (MvPolynomial.X (x, j) + C (1 / 2) * C (w x j)) =
      ppoly w x + C (1 / 2) * C (qnum w x) := by
    rw [hq, ppoly, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3, h4]
  have e2 : (C (1 / 2) : MvPolynomial (X × Fin d) ℝ) = C (1 / 8) * 4 := by
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have e4 : (C (1 / 4) : MvPolynomial (X × Fin d) ℝ) = C (1 / 8) * 2 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  have e8 : (C (1 / 8) : MvPolynomial (X × Fin d) ℝ) * 8 = 1 := by
    rw [← map_ofNat C 8, ← map_mul]
    norm_num
  rw [e2, e4, map_ofNat]
  set e : MvPolynomial (X × Fin d) ℝ := C (1 / 8) with he
  linear_combination (-(e * C (qnum w x) ^ 2 * (1 + 8 * e)) - 4 * e * ppoly w x * C (qnum w x)) *
    e8

theorem movingFour_eq :
    movingFour w g₁ g₂ A P₄ P₆ =
      commonFour w P₆ + (∑ c, pderiv c (commonTwo w P₄) * phi w g₁ c) +
        adjoint (block d A) (psi w g₁ g₂) +
        C (1 / 2) * ∑ i, ∑ c, (C (block d A c i) * phi w g₁ c * phi w g₁ i +
          pderiv c (phi w g₁ i) * pderiv i (phi w g₁ c)) := by
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl
    fun x _ => site_identity w g₁ g₂ x
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hsum
  rw [← Fintype.sum_prod_type' (fun x j =>
      (C (w x j) + MvPolynomial.X (x, j)) * phi w g₁ (x, j)),
    ← Fintype.sum_prod_type' (fun x j => pderiv (x, j) (psi w g₁ g₂ (x, j))),
    ← trace_phi w g₁] at hsum
  have hP : ∑ c, pderiv c (commonTwo w P₄) * phi w g₁ c =
      (∑ c, pderiv c P₄ * phi w g₁ c) -
        ∑ c : X × Fin d, (C (w c.1 c.2) + MvPolynomial.X c) * phi w g₁ c := by
    simp only [sum_pderiv_commonTwo, sub_mul, Finset.sum_sub_distrib]
  unfold movingFour commonFour adjoint
  rw [hP]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_add]
  linear_combination hsum

end Change

end SigmaModel.RegularChartIdentity
