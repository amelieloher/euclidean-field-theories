module

public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Poly
public import SigmaModel.Defs.Euclid.Parameters
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

/-!
# Integrating out the coordinates of a polynomial, for `GaussianFreeEnergy` (P2:L2714–2735)

Parameter derivatives of polynomial expressions, and the polynomial in the parameters obtained
by integrating a polynomial in parameters and coordinates.
-/

public section

open Finset MvPolynomial MeasureTheory SigmaModel.Stiff

namespace SigmaModel.GaussianFreeEnergy

variable {σ κ E : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Fintype E]

theorem hasFDerivAt_eval (Q : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasFDerivAt (fun x => eval x Q)
      (∑ i, eval x (pderiv i Q) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i)
      x := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero, zero_smul, sum_const_zero]
    exact hasFDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, add_smul, sum_add_distrib]
    exact hp.fun_add hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (hasFDerivAt_apply k x)).congr_fderiv ?_
    ext v
    have h (i : σ) : eval x (pderiv i (p * X k)) =
        eval x (pderiv i p) * x k + eval x p * (Pi.single k 1 : σ → ℝ) i := by
      rw [pderiv_mul, map_add, map_mul, map_mul, eval_X, pderiv_X]
      congr 2
      rcases eq_or_ne i k with h | h
      · subst h
        simp
      · simp [h, h.symm]
    have hs : ∑ i, eval x p * (Pi.single k 1 : σ → ℝ) i * v i = eval x p * v k := by
      rw [sum_eq_single k]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    simp only [add_apply, smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, h, add_mul, sum_add_distrib, hs, mul_sum]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem coordDeriv_eval (Q : MvPolynomial σ ℝ) (i : σ) (x : σ → ℝ) :
    Bg.coordDeriv i (fun x => eval x Q) x = eval x (pderiv i Q) := by
  rw [Bg.coordDeriv, (hasFDerivAt_eval Q x).fderiv, _root_.sum_apply, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem paramPartial_eval (Q : MvPolynomial κ ℝ) (J : List κ) :
    euclidParamPartial (fun θ => eval θ Q) J = fun θ => eval θ (dl J Q) := by
  induction J with
  | nil => rfl
  | cons k J ih =>
    funext θ
    rw [euclidParamPartial, ih, coordDeriv_eval, dl_cons]

/-- Substitution of the coordinates. -/
noncomputable def spec (y : E → ℝ) : MvPolynomial (κ ⊕ E) ℝ →ₐ[ℝ] MvPolynomial κ ℝ :=
  aeval (Sum.elim X (fun i => C (y i)))

omit [Fintype κ] [DecidableEq κ] [Fintype E] in
theorem eval_spec (θ : κ → ℝ) (y : E → ℝ) (P : MvPolynomial (κ ⊕ E) ℝ) :
    eval θ (spec y P) = eval (Sum.elim θ y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [spec]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h : eval θ (spec y (X k)) = Sum.elim θ y k := by
      rcases k with k | k <;> simp [spec]
    rw [map_mul, map_mul, map_mul, eval_X, hp, h]

omit [Fintype κ] [Fintype E] in
theorem pderiv_spec (k : κ) (y : E → ℝ) (P : MvPolynomial (κ ⊕ E) ℝ) :
    pderiv k (spec y P) = spec y (pderiv (Sum.inl k) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [spec]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have h : pderiv k (spec y (X i)) = spec y (pderiv (Sum.inl k) (X i)) := by
      rcases i with i | i
      · rcases eq_or_ne i k with h | h
        · subst h
          simp [spec]
        · rw [pderiv_X_of_ne (by simpa using h), map_zero]
          simp [spec, h]
      · rw [pderiv_X_of_ne (by simp), map_zero]
        simp [spec]
    simp only [map_mul, pderiv_mul, map_add, hp, h]

omit [Fintype E] in
theorem coordDeriv_elim (P : MvPolynomial (κ ⊕ E) ℝ) (y : E → ℝ) (k : κ) (θ : κ → ℝ) :
    Bg.coordDeriv k (fun θ => eval (Sum.elim θ y) P) θ =
      eval (Sum.elim θ y) (pderiv (Sum.inl k) P) := by
  have h : (fun θ : κ → ℝ => eval (Sum.elim θ y) P) = fun θ => eval θ (spec y P) := by
    funext t
    rw [eval_spec]
  rw [h, coordDeriv_eval, pderiv_spec, eval_spec]

omit [Fintype E] in
theorem paramPartial_elim (P : MvPolynomial (κ ⊕ E) ℝ) (y : E → ℝ) (J : List κ) :
    euclidParamPartial (fun θ => eval (Sum.elim θ y) P) J =
      fun θ => eval (Sum.elim θ y) (dl (J.map Sum.inl) P) := by
  induction J with
  | nil => rfl
  | cons k J ih =>
    funext θ
    rw [euclidParamPartial, ih, coordDeriv_elim, List.map_cons, dl_cons]

omit [Fintype κ] [DecidableEq κ] [Fintype E] in
theorem eval_sub0 (y : E → ℝ) (P : MvPolynomial (κ ⊕ E) ℝ) :
    eval y (sub0 P) = eval (Sum.elim 0 y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sub0]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h : eval y (sub0 (X k)) = Sum.elim (0 : κ → ℝ) y k := by
      rcases k with k | k <;> simp
    rw [map_mul, map_mul, map_mul, eval_X, hp, h]

private noncomputable def leftExp (a : κ ⊕ E →₀ ℕ) : κ →₀ ℕ :=
  a.comapDomain Sum.inl Sum.inl_injective.injOn

private noncomputable def rightExp (a : κ ⊕ E →₀ ℕ) : E →₀ ℕ :=
  a.comapDomain Sum.inr Sum.inr_injective.injOn

/-- Integration of the coordinates, as a polynomial in the parameters. -/
noncomputable def avg (γ : Measure (E → ℝ)) :
    MvPolynomial (κ ⊕ E) ℝ →ₗ[ℝ] MvPolynomial κ ℝ :=
  (basisMonomials (κ ⊕ E) ℝ).constr ℝ fun a =>
    (∫ y, eval y (monomial (rightExp a) 1) ∂γ) • monomial (leftExp a) 1

omit [Fintype κ] [DecidableEq κ] [Fintype E] in
private theorem avg_monomial (γ : Measure (E → ℝ)) (a : κ ⊕ E →₀ ℕ) (c : ℝ) :
    avg γ (monomial a c) =
      c • (∫ y, eval y (monomial (rightExp a) 1) ∂γ) • monomial (leftExp a) 1 := by
  have h : monomial a c = c • basisMonomials (κ ⊕ E) ℝ a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, avg, Module.Basis.constr_basis]

omit [DecidableEq κ] in
private theorem eval_monomial_split (θ : κ → ℝ) (y : E → ℝ) (a : κ ⊕ E →₀ ℕ) (c : ℝ) :
    eval (Sum.elim θ y) (monomial a c) =
      c * eval θ (monomial (leftExp a) 1) * eval y (monomial (rightExp a) 1) := by
  rw [eval_monomial, eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, one_mul, one_mul,
    mul_assoc]
  simp [leftExp, rightExp]

omit [DecidableEq κ] in
theorem eval_avg (γ : Measure (E → ℝ))
    (hγ : ∀ Q : MvPolynomial E ℝ, Integrable (fun y => eval y Q) γ)
    (θ : κ → ℝ) (P : MvPolynomial (κ ⊕ E) ℝ) :
    eval θ (avg γ P) = ∫ y, eval (Sum.elim θ y) P ∂γ := by
  have hint (P : MvPolynomial (κ ⊕ E) ℝ) : Integrable (fun y => eval (Sum.elim θ y) P) γ := by
    have h : (fun y => eval (Sum.elim θ y) P) =
        fun y => eval y (aeval (Sum.elim (fun k => C (θ k)) X) P) := by
      funext y
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p k hp =>
        have h : eval y (aeval (Sum.elim (fun k => C (θ k)) X) (X k : MvPolynomial (κ ⊕ E) ℝ)) =
            Sum.elim θ y k := by
          rcases k with k | k <;> simp
        rw [map_mul, map_mul, map_mul, eval_X, hp, h]
    rw [h]
    exact hγ _
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    simp only [eval_monomial_split, integral_const_mul, avg_monomial, smul_eval]
    ring
  | add p q hp hq =>
    simp only [map_add]
    rw [hp, hq, integral_add (hint p) (hint q)]

omit [Fintype κ] [DecidableEq κ] [Fintype E] in
theorem pderiv_avg (γ : Measure (E → ℝ)) (k : κ) (P : MvPolynomial (κ ⊕ E) ℝ) :
    pderiv k (avg γ P) = avg γ (pderiv (Sum.inl k) P) := by
  classical
  have h : (pderiv k : Derivation ℝ (MvPolynomial κ ℝ) _).toLinearMap ∘ₗ avg γ =
      avg γ ∘ₗ (pderiv (Sum.inl k) : Derivation ℝ (MvPolynomial (κ ⊕ E) ℝ) _).toLinearMap := by
    refine (basisMonomials (κ ⊕ E) ℝ).ext fun a => ?_
    have hr : rightExp (a - Finsupp.single (Sum.inl k) 1) = rightExp a := by
      ext i
      simp [rightExp]
    have hl : leftExp (a - Finsupp.single (Sum.inl k) 1) = leftExp a - Finsupp.single k 1 := by
      ext i
      simp [leftExp, Finsupp.single_apply]
    have hk : leftExp a k = a (Sum.inl k) := rfl
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, coe_basisMonomials, pderiv_monomial,
      avg_monomial, one_mul, one_smul, hr, hl, hk, smul_monomial, smul_eq_mul, mul_one]
    congr 1
    ring
  exact LinearMap.congr_fun h P

omit [Fintype κ] [DecidableEq κ] [Fintype E] in
theorem dl_avg (γ : Measure (E → ℝ)) (J : List κ) (P : MvPolynomial (κ ⊕ E) ℝ) :
    dl J (avg γ P) = avg γ (dl (J.map Sum.inl) P) := by
  induction J with
  | nil => rfl
  | cons k J ih => rw [dl_cons, ih, pderiv_avg, List.map_cons, dl_cons]

omit [DecidableEq κ] in
theorem eval_zero_avg (γ : Measure (E → ℝ))
    (hγ : ∀ Q : MvPolynomial E ℝ, Integrable (fun y => eval y Q) γ)
    (P : MvPolynomial (κ ⊕ E) ℝ) :
    eval 0 (avg γ P) = ∫ y, eval y (sub0 P) ∂γ := by
  rw [eval_avg γ hγ]
  simp only [eval_sub0]

end SigmaModel.GaussianFreeEnergy
