module

public import SigmaModel.Statements.Stable.PDE
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The single-site Laguerre differential equation, `RotorSiteEquation`, L6447–L6452. -/

public section

open MvPolynomial

namespace SigmaModel

private noncomputable def siteCoeff (b : ℝ) (N k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k * N.descFactorial k) /
    ((k.factorial : ℝ) * (4 * (N : ℝ)) ^ k *
      ∏ j ∈ Finset.range k, (b + (j : ℝ)))

private theorem coeff_laguerreFactor (b : ℝ) (N k : ℕ) :
    (Bg.laguerreFactor b N).coeff k = siteCoeff b N k := by
  rw [Bg.laguerreFactor, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · rename_i hk
    have hz : N.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [siteCoeff, hz]

private theorem siteCoeff_succ (b : ℝ) (hb : 0 < b) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    4 * (N : ℝ) * ((k : ℝ) + 1) * (b + k) * siteCoeff b N (k + 1) =
      ((k : ℝ) - N) * siteCoeff b N k := by
  by_cases hk : k ≤ N
  · have hr : 0 < ∏ j ∈ Finset.range k, (b + (j : ℝ)) :=
      Finset.prod_pos fun j _ => by positivity
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [siteCoeff, Nat.descFactorial_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, Nat.cast_sub hk, pow_succ, Finset.prod_range_succ]
    field_simp
    ring
  · have h₀ : N.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [siteCoeff, h₀]

private theorem coeff_X_derivative (f : Polynomial ℝ) (k : ℕ) :
    (Polynomial.X * f.derivative).coeff k = (k : ℝ) * f.coeff k := by
  cases k <;>
    simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Nat.cast_succ, mul_comm]

private theorem laguerreODE (b : ℝ) (hb : 0 < b) (N : ℕ) (hN : 0 < N) :
    let f := Bg.laguerreFactor b N
    Polynomial.C (4 * (N : ℝ)) *
        (Polynomial.X * f.derivative.derivative + Polynomial.C b * f.derivative) =
      Polynomial.X * f.derivative - Polynomial.C (N : ℝ) * f := by
  dsimp only
  ext k
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
    coeff_X_derivative, Polynomial.coeff_derivative, coeff_laguerreFactor]
  linear_combination siteCoeff_succ b hb N hN k

private theorem pderiv_aeval_site {σ : Type*} (j : σ) (q : MvPolynomial σ ℝ)
    (f : Polynomial ℝ) :
    pderiv j (Polynomial.aeval q f) = Polynomial.aeval q f.derivative * pderiv j q := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg, add_mul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_eq, pderiv_C_mul, pderiv_pow, map_mul, map_natCast]
    ring

namespace RotorEquation

variable {V : Type*} {d : ℕ}

/-- The coordinate derivative of a shifted coordinate. -/
theorem partial_shifted [DecidableEq (V × Fin (d + 1))]
    (j k : V × Fin (d + 1)) (c : ℝ) :
    pderiv j (X k + C c : RotorPoly V d) = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst k
    simp
  · simp [map_add, pderiv_X_of_ne h, h]

/-- A sum in the Euler operator for a polynomial supported at one site. -/
theorem euler_at_site [Fintype V] (i : V) (a : V × Fin (d + 1) → ℝ) (p : RotorPoly V d)
    (hp : ∀ j : V × Fin (d + 1), j.1 ≠ i → pderiv j p = 0) :
    rotorEuler a p = ∑ j : Fin (d + 1), (X (i, j) + C (a (i, j))) * pderiv (i, j) p := by
  classical
  rw [rotorEuler, Fintype.sum_prod_type]
  exact Finset.sum_eq_single i
    (fun k _ hk => by simp [rotorPartial, fun j => hp (k, j) hk]) (by simp)

private theorem partial_quad_off (i : V) (a : Fin (d + 1) → ℝ)
    (j : V × Fin (d + 1)) (hj : j.1 ≠ i) :
    pderiv j (lorentzSquare (fun k => X (i, k) + C (a k)) : RotorPoly V d) = 0 := by
  classical
  have h (k : Fin (d + 1)) :
      pderiv j (X (i, k) + C (a k) : RotorPoly V d) = 0 := by
    rw [partial_shifted, ite_eq_right (fun h => hj (congrArg Prod.fst h).symm)]
  simp [lorentzSquare, lorentzPair, h]

/-- The single-site factor has zero partial derivatives at all other sites. -/
theorem siteFactor_partial_off (i : V) (N : ℕ) (a : Fin (d + 1) → ℝ)
    (j : V × Fin (d + 1)) (hj : j.1 ≠ i) : pderiv j (rotorSiteFactor i N a) = 0 := by
  rw [rotorSiteFactor, pderiv_aeval_site, partial_quad_off i a j hj, mul_zero]

private theorem partial_quad (i : V) (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    pderiv (i, j) (lorentzSquare (fun k => X (i, k) + C (a k)) : RotorPoly V d) =
      (if j = 0 then 2 else -2) * (X (i, j) + C (a j)) := by
  classical
  let z (k : Fin (d + 1)) : RotorPoly V d := X (i, k) + C (a k)
  change pderiv (i, j) (lorentzSquare z) = _ * z j
  have h (k : Fin (d + 1)) : pderiv (i, j) (z k) = if k = j then 1 else 0 := by
    simp only [z, partial_shifted, Prod.mk.injEq, true_and]
  have hs (k : Fin (d + 1)) :
      pderiv (i, j) (z k * z k) = if k = j then 2 * z k else 0 := by
    rw [pderiv_mul, h]
    split <;> simp [two_mul]
  simp only [lorentzSquare, lorentzPair, map_sub, map_sum, hs]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp [Finset.sum_ite_eq', Fin.succ_inj, Ne.symm (Fin.succ_ne_zero k), neg_mul]

/-- The diagonal bond is the longitudinal second derivative minus the transverse ones. -/
theorem wave_apply (i : V) (p : RotorPoly V d) :
    rotorBondDeriv d i i p =
      pderiv (i, 0) (pderiv (i, 0) p) -
        ∑ j : Fin d, pderiv (i, j.succ) (pderiv (i, j.succ) p) := by
  simp only [rotorBondDeriv, rotorPartial, LinearMap.sub_apply, LinearMap.sum_apply,
    Module.End.mul_apply, Derivation.coeFn_coe]

private theorem second_aeval (j : V × Fin (d + 1)) (q : RotorPoly V d)
    (f : Polynomial ℝ) :
    pderiv j (pderiv j (Polynomial.aeval q f)) =
      pderiv j q * pderiv j q * Polynomial.aeval q f.derivative.derivative +
        pderiv j (pderiv j q) * Polynomial.aeval q f.derivative := by
  rw [pderiv_aeval_site, pderiv_mul, pderiv_aeval_site]
  ring

/-- The diagonal wave operator applied to a univariate polynomial in a scalar field. -/
theorem wave_aeval (i : V) (q : RotorPoly V d) (f : Polynomial ℝ) :
    rotorBondDeriv d i i (Polynomial.aeval q f) =
      lorentzSquare (fun j => pderiv (i, j) q) *
        Polynomial.aeval q f.derivative.derivative +
      rotorBondDeriv d i i q * Polynomial.aeval q f.derivative := by
  simp only [wave_apply, second_aeval, Finset.sum_add_distrib, ← Finset.sum_mul,
    lorentzSquare, lorentzPair, sub_mul]
  abel

private theorem square_partial_quad (i : V) (a : Fin (d + 1) → ℝ) :
    let q : RotorPoly V d := lorentzSquare (fun j => X (i, j) + C (a j))
    lorentzSquare (fun j => pderiv (i, j) q) = 4 * q := by
  let z (j : Fin (d + 1)) : RotorPoly V d := X (i, j) + C (a j)
  change lorentzSquare (fun j => pderiv (i, j) (lorentzSquare z)) = 4 * lorentzSquare z
  have h (j : Fin d) : (-2 * z j.succ) * (-2 * z j.succ) = 4 * (z j.succ * z j.succ) := by
    ring
  simp_rw [show ∀ j, pderiv (i, j) (lorentzSquare z) =
    (if j = 0 then 2 else -2) * z j from partial_quad i a]
  simp only [lorentzSquare, lorentzPair, ite_true, Fin.succ_ne_zero,
    ite_false, h, ← Finset.mul_sum, mul_sub]
  ring

private theorem wave_quad (i : V) (a : Fin (d + 1) → ℝ) :
    rotorBondDeriv d i i (lorentzSquare (fun j => X (i, j) + C (a j))) =
      (2 : RotorPoly V d) * ((d : RotorPoly V d) + 1) := by
  classical
  simp only [wave_apply, partial_quad, ite_true, Fin.succ_ne_zero, ite_false,
    pderiv_mul, map_add, pderiv_C, pderiv_X_self, add_zero,
    show ∀ j : V × Fin (d + 1), pderiv j (2 : RotorPoly V d) = 0 from
      fun j => by rw [← one_add_one_eq_two, map_add, pderiv_one, add_zero],
    map_neg, neg_zero, zero_mul, zero_add, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem euler_site_aeval [Fintype V] (i : V) (a : V × Fin (d + 1) → ℝ)
    (f : Polynomial ℝ) :
    let q : RotorPoly V d := lorentzSquare (fun j => X (i, j) + C (a (i, j)))
    rotorEuler a (Polynomial.aeval q f) = 2 * q * Polynomial.aeval q f.derivative := by
  dsimp only
  rw [euler_at_site i a _ (fun j hj => by
    rw [pderiv_aeval_site, partial_quad_off i _ j hj, mul_zero])]
  let z (j : Fin (d + 1)) : RotorPoly V d := X (i, j) + C (a (i, j))
  let f' := Polynomial.aeval (lorentzSquare z) f.derivative
  change ∑ j, z j * pderiv (i, j) (Polynomial.aeval (lorentzSquare z) f) =
    2 * lorentzSquare z * f'
  trans (∑ j, z j * ((if j = 0 then 2 else -2) * z j)) * f'
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pderiv_aeval_site, show pderiv (i, j) (lorentzSquare z) = _ from
      partial_quad i (fun k => a (i, k)) j]
    change z j * (f' * _) = _
    ring
  congr 1
  have h (j : Fin d) : z j.succ * (-2 * z j.succ) = -(2 * (z j.succ * z j.succ)) := by
    ring
  rw [Fin.sum_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, h, Finset.sum_neg_distrib,
    ← Finset.mul_sum, lorentzSquare, lorentzPair]
  ring

private theorem site_equation {V : Type*} [Fintype V] {d : ℕ}
    (i : V) (N : ℕ) (a : V × Fin (d + 1) → ℝ) (hN : 0 < N) :
    let p := rotorSiteFactor i N (fun j => a (i, j))
    ((2 * N : ℕ) : ℝ) • rotorBondDeriv d i i p =
      rotorEuler a p - ((2 * N : ℕ) : ℝ) • p := by
  let b : ℝ := (d + 1 : ℕ) / 2
  let f := Bg.laguerreFactor b N
  let q : RotorPoly V d := lorentzSquare (fun j => X (i, j) + C (a (i, j)))
  have hb : 0 < b := by dsimp [b]; positivity
  have h := congrArg (Polynomial.aeval q) (laguerreODE b hb N hN)
  simp only [map_mul, map_add, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    algebraMap_eq, map_ofNat, map_natCast] at h
  have hdim : (2 : RotorPoly V d) * ((d : RotorPoly V d) + 1) = 4 * C b := by
    have he : (2 : ℝ) * ((d : ℝ) + 1) = 4 * b := by
      simp only [b, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [map_mul, map_add, map_natCast, map_one, map_ofNat] using congrArg
      (C : ℝ →+* RotorPoly V d) he
  change ((2 * N : ℕ) : ℝ) • rotorBondDeriv d i i (Polynomial.aeval q f) =
    rotorEuler a (Polynomial.aeval q f) - ((2 * N : ℕ) : ℝ) • Polynomial.aeval q f
  rw [wave_aeval, euler_site_aeval, show rotorBondDeriv d i i q = _ from wave_quad i _,
    show lorentzSquare (fun j => pderiv (i, j) q) = 4 * q from square_partial_quad i _,
    hdim]
  simp only [← C_mul', Nat.cast_mul, map_mul, map_natCast]
  change _ = 2 * q * Polynomial.aeval q f.derivative - _
  change 4 * (N : RotorPoly V d) *
      (q * Polynomial.aeval q f.derivative.derivative + C b * Polynomial.aeval q f.derivative) =
    q * Polynomial.aeval q f.derivative - (N : RotorPoly V d) * Polynomial.aeval q f at h
  linear_combination 2 * h

end RotorEquation

theorem RotorSiteEquation.proof : RotorSiteEquation.Stmt := by
  intro d V _ i N a hN
  exact RotorEquation.site_equation i N a hN

end SigmaModel
