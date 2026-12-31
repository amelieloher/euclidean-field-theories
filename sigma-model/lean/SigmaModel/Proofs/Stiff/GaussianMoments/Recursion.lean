module

public import SigmaModel.Proofs.Stiff.GaussianMoments.Polynomial

/-! # Degree induction for GaussianMoments (P2:L2719–2724). -/

public section

open Finset Matrix MvPolynomial

namespace SigmaModel.GaussianMoments

open Stiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A row sum bound controls a matrix applied to uniformly bounded entries. -/
theorem row_abs_le (B : Matrix ι ι ℝ) (i : ι) {Λ H : ℝ} (hH : 0 ≤ H)
    (hB : ∑ j, |B i j| ≤ Λ) (v : ι → ℝ) (hv : ∀ j, |v j| ≤ H) :
    |∑ j, B i j * v j| ≤ Λ * H := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hB hH

/-- Degree-dependent constant for a moment recursion with a bounded forcing term. -/
def recursionBound (Λ : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => Λ * ((d : ℝ) * recursionBound Λ d + 1)

theorem recursionBound_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (d : ℕ) :
    0 ≤ recursionBound Λ d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact mul_nonneg hΛ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ih) zero_le_one)

omit [Fintype ι] in
private theorem derivative_unit_le (j : ι) (m : ι →₀ ℕ) (d : ℕ)
    (hm : m.sum (fun _ n => n) ≤ d) :
    coefficientSum (pderiv j (monomial m (1 : ℝ))) ≤ (d : ℝ) := by
  rw [pderiv_monomial, coefficientSum_monomial, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h : m j ≤ m.sum (fun _ n => n) := by
    by_cases hj : j ∈ m.support
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
    · simp [Finsupp.notMem_support_iff.mp hj]
  exact_mod_cast h.trans hm

/-- A linear functional vanishing on constants is bounded by the forcing in its
coordinate recursion. The bound depends only on degree and the absolute row sums. -/
theorem recursion_bound (B : Matrix ι ι ℝ) {Λ H : ℝ} (hΛ : 0 ≤ Λ) (hH : 0 ≤ H)
    (hB : ∀ i, ∑ j, |B i j| ≤ Λ) (D : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h1 : D 1 = 0) (E : ι → MvPolynomial ι ℝ → ℝ)
    (d : ℕ) (hE : ∀ j P, P.totalDegree < d → |E j P| ≤ coefficientSum P * H)
    (hstep : ∀ i P, P.totalDegree < d →
      D (X i * P) = ∑ j, B i j * (D (pderiv j P) - E j P))
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ d) :
    |D P| ≤ coefficientSum P * (recursionBound Λ d * H) := by
  induction d generalizing P with
  | zero =>
    apply linear_le_of_monomial D 0 _ (P := P) _ hP
    intro m hm
    have he : m = 0 := by
      by_contra hn
      obtain ⟨_, _, _, h⟩ := split_monomial hn
      omega
    simp [he, ← one_def, h1, recursionBound]
  | succ d ih =>
    apply linear_le_of_monomial D (d + 1) _ (P := P) _ hP
    intro m hm
    by_cases he : m = 0
    · rw [he, ← one_def, h1, abs_zero]
      exact mul_nonneg (recursionBound_nonneg hΛ _) hH
    obtain ⟨i, n, heq, hn⟩ := split_monomial he
    let Q : MvPolynomial ι ℝ := monomial n 1
    have hd : n.sum (fun _ e => e) ≤ d := by omega
    have hQ : Q.totalDegree ≤ d := (totalDegree_monomial_le _ _).trans hd
    have hnorm : coefficientSum Q = 1 := by simp [Q, coefficientSum_monomial]
    have hmul : monomial m (1 : ℝ) = X i * Q := by
      simp [heq, Q, X, monomial_mul_monomial, add_comm]
    rw [hmul, hstep i Q (by omega), recursionBound]
    have hK := recursionBound_nonneg hΛ d
    rw [mul_assoc]
    refine row_abs_le B i (mul_nonneg (by positivity) hH) (hB i) _ fun j => ?_
    have hp := (totalDegree_pderiv_le j Q).trans hQ
    have hg := ih (fun j R hr => hE j R (by omega)) (fun j R hr => hstep j R (by omega)) _ hp
    have hs := hE j Q (by omega)
    rw [hnorm, one_mul] at hs
    calc
      |D (pderiv j Q) - E j Q| ≤ |D (pderiv j Q)| + |E j Q| := abs_sub _ _
      _ ≤ (d : ℝ) * (recursionBound Λ d * H) + H :=
        add_le_add (hg.trans (mul_le_mul_of_nonneg_right
          (derivative_unit_le j n d (by omega)) (mul_nonneg hK hH))) hs
      _ = ((d : ℝ) * recursionBound Λ d + 1) * H := by ring

end SigmaModel.GaussianMoments
