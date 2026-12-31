module

public import Phi44.Defs.S7.Energy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! Derivatives at zero of the homogeneous polynomials in lines 1905 and 1921. -/

open Finset
open scoped ContDiff

namespace Phi44.Proofs.StepWick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public noncomputable def twoPowers (u v : E →L[ℝ] ℝ) (p q : ℕ) (x : E) : ℝ :=
  u x ^ p * v x ^ q

public theorem twoPowers_smooth (u v : E →L[ℝ] ℝ) (p q : ℕ) :
    ContDiff ℝ ∞ (twoPowers u v p q) :=
  (u.contDiff.pow p).mul (v.contDiff.pow q)

private theorem twoPowers_first (u v : E →L[ℝ] ℝ) (p q : ℕ) (x w : E) :
    fderiv ℝ (twoPowers u v p q) x w =
      ((p : ℝ) * u w) * twoPowers u v (p - 1) q x +
      ((q : ℝ) * v w) * twoPowers u v p (q - 1) x := by
  change fderiv ℝ (fun z => u z ^ p * v z ^ q) x w = _
  rw [((u.hasFDerivAt.pow p).fun_mul (v.hasFDerivAt.pow q)).fderiv]
  simp only [twoPowers, _root_.add_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

private theorem nat_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by simp

private theorem iterated_mul_const {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (k : ℕ) (x : E) (w : Fin k → E) :
    iteratedFDeriv ℝ k (fun z => a * f z) x w = a * iteratedFDeriv ℝ k f x w :=
  congrArg (fun L : E [×k]→L[ℝ] ℝ => L w)
    (iteratedFDeriv_const_smul_apply' (a := a) (hf.of_le (nat_le_infty k)).contDiffAt)

/-- An order above the degree annihilates the product of two powers. -/
public theorem twoPowers_high (u v : E →L[ℝ] ℝ) (k p q : ℕ) (hk : p + q < k)
    (x : E) (w : Fin k → E) : iteratedFDeriv ℝ k (twoPowers u v p q) x w = 0 := by
  induction k generalizing p q with
  | zero => omega
  | succ k ih =>
    rw [iteratedFDeriv_succ_apply_right]
    let L := ContinuousLinearMap.apply ℝ ℝ (w (Fin.last k))
    have hF : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ (twoPowers u v p q)) :=
      (twoPowers_smooth u v p q).fderiv_right (by simp)
    have h := L.iteratedFDeriv_comp_left hF.contDiffAt (x := x) (le_refl (k : ℕ∞ω))
    have h' := congrArg (fun M : E [×k]→L[ℝ] ℝ => M (Fin.init w)) h
    change iteratedFDeriv ℝ k (fun z => fderiv ℝ (twoPowers u v p q) z (w (Fin.last k))) x (Fin.init w) = _ at h'
    change _ = (iteratedFDeriv ℝ k (fderiv ℝ (twoPowers u v p q)) x (Fin.init w)) (w (Fin.last k)) at h'
    rw [← h', funext (fun z => twoPowers_first u v p q z (w (Fin.last k)))]
    have hs (r s : ℕ) (a : ℝ) : ContDiffAt ℝ (k : ℕ∞ω) (fun z => a * twoPowers u v r s z) x :=
      ((contDiff_const.mul (twoPowers_smooth u v r s)).of_le (nat_le_infty k)).contDiffAt
    rw [fun_iteratedFDeriv_add_apply (hs _ _ _) (hs _ _ _), _root_.add_apply,
      iterated_mul_const (twoPowers_smooth u v _ _), iterated_mul_const (twoPowers_smooth u v _ _)]
    have hp : (p : ℝ) * u (w (Fin.last k)) *
        iteratedFDeriv ℝ k (twoPowers u v (p - 1) q) x (Fin.init w) = 0 := by
      by_cases h : p = 0
      · simp [h]
      · rw [ih (p - 1) q (by omega), mul_zero]
    have hq : (q : ℝ) * v (w (Fin.last k)) *
        iteratedFDeriv ℝ k (twoPowers u v p (q - 1)) x (Fin.init w) = 0 := by
      by_cases h : q = 0
      · simp [h]
      · rw [ih p (q - 1) (by omega), mul_zero]
    rw [hp, hq, add_zero]

/-- At the origin only the homogeneous component of the derivative's order can survive. -/
public theorem twoPowers_low (u v : E →L[ℝ] ℝ) (k p q : ℕ) (hk : k < p + q)
    (w : Fin k → E) : iteratedFDeriv ℝ k (twoPowers u v p q) 0 w = 0 := by
  let F := twoPowers u v p q
  have he (z : E) : F ((2 : ℝ) • z) = (2 : ℝ) ^ (p + q) * F z := by
    simp only [F, twoPowers, map_smul, smul_eq_mul, mul_pow, pow_add]
    ring
  have h := congrArg (fun T => T (0 : E) w)
    (iteratedFDeriv_comp_const_smul (2 : ℝ) ((twoPowers_smooth u v p q).of_le (nat_le_infty k)))
  change iteratedFDeriv ℝ k (fun z => F ((2 : ℝ) • z)) 0 w =
    ((2 : ℝ) ^ k • iteratedFDeriv ℝ k F ((2 : ℝ) • 0)) w at h
  rw [funext he, iterated_mul_const (twoPowers_smooth u v p q)] at h
  simp only [smul_zero, _root_.smul_apply, smul_eq_mul] at h
  have ha : (2 : ℝ) ^ k < (2 : ℝ) ^ (p + q) := pow_lt_pow_right₀ (by norm_num) hk
  exact (mul_eq_zero.mp (show ((2 : ℝ) ^ (p + q) - (2 : ℝ) ^ k) *
    iteratedFDeriv ℝ k F 0 w = 0 by rw [sub_mul, h, sub_self])).resolve_left
      (sub_ne_zero.mpr ha.ne')

/-- The order-two term with one line to each vertex. -/
public theorem product_linear_second (u v : E →L[ℝ] ℝ) (x : E) (w : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (twoPowers u v 1 1) x w = u (w 0) * v (w 1) + u (w 1) * v (w 0) := by
  rw [iteratedFDeriv_two_apply]
  let L := ContinuousLinearMap.apply ℝ ℝ (w 1)
  have he (z : E) : L (fderiv ℝ (twoPowers u v 1 1) z) = u (w 1) * v z + v (w 1) * u z := by
    simp only [L, ContinuousLinearMap.apply_apply, twoPowers_first, twoPowers, Nat.cast_one, Nat.reduceSub,
      one_mul, pow_zero, pow_one, mul_one]
  have hD1 : ContDiff ℝ 1 (fderiv ℝ (twoPowers u v 1 1)) :=
    (twoPowers_smooth u v 1 1).fderiv_right (by simp)
  have hD := hD1.differentiable (by simp) x
  have heq := congrArg (fun M : E →L[ℝ] ℝ => M (w 0))
    (L.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  change _ = ((fderiv ℝ (fderiv ℝ (twoPowers u v 1 1)) x) (w 0)) (w 1) at heq
  rw [← heq]
  change fderiv ℝ (fun z => L (fderiv ℝ (twoPowers u v 1 1) z)) x (w 0) = _
  rw [funext he, (((v.hasFDerivAt.const_mul (u (w 1))).fun_add (u.hasFDerivAt.const_mul (v (w 1))))).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

variable {N : ℕ} [NeZero N] {k : ℕ}

public theorem jet_sum {I : Type*} (s : Finset I) (F : I → TorusField N → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (x : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (fun y => ∑ i ∈ s, F i y) x xs = ∑ i ∈ s, derivEntry k (F i) x xs := by
  simp only [derivEntry, iteratedFDeriv_fun_sum_apply (fun i hi => ((hF i hi).of_le (nat_le_infty k)).contDiffAt),
    _root_.sum_apply]

public theorem jet_mul (F : TorusField N → ℝ) (hF : ContDiff ℝ ∞ F) (a : ℝ)
    (x : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (fun y => a * F y) x xs = a * derivEntry k F x xs :=
  iterated_mul_const hF a k x _

public theorem jet_add (F G : TorusField N → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (x : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (fun y => F y + G y) x xs = derivEntry k F x xs + derivEntry k G x xs := by
  simp only [derivEntry, fun_iteratedFDeriv_add_apply ((hF.of_le (nat_le_infty k)).contDiffAt)
    ((hG.of_le (nat_le_infty k)).contDiffAt), _root_.add_apply]

end Phi44.Proofs.StepWick
