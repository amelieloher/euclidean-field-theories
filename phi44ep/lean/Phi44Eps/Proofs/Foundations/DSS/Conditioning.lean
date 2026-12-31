module

public import Phi44Eps.Proofs.Foundations.DSS.SignMean
import Mathlib.Tactic.FieldSimp

/-!
# Conditioning on one sign

For the inequality of Ding, Song and Sun. If the sign at `v` is `a = ±1`, the other signs are the system with the field
`g + a J(·,v)` off `v`. The site `v` is not removed: `cutMatrix J v` has no coupling to `v`, and `condField J v g a` vanishes there.

* `signMean_self`: the mean at `v` is `tanh (g v + effField J v g)`;
* `signMean_of_ne`: the mean at `o ≠ v` is an affine function of it, with the coefficients of the two conditional means;
* `condField_update`: the conditional fields and `effField J v g` do not depend on `g v`.
-/

@[expose] public noncomputable section

namespace Phi44Eps.Proofs.DSS

open Signs Function

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The matrix `J` without the couplings to `v`. -/
def cutMatrix (J : Matrix X X ℝ) (v : X) : Matrix X X ℝ := fun x y => if x = v ∨ y = v then 0 else J x y

omit [Fintype X] in
/-- The field on the other sites if the spin at `v` is `a`. -/
def condField (J : Matrix X X ℝ) (v : X) (g : X → ℝ) (a : ℝ) : X → ℝ := fun x => if x = v then 0 else g x + a * J x v

omit [Fintype X] in
theorem isFerromagnetic_cutMatrix {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (v : X) : IsFerromagnetic (cutMatrix J v) := by
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
  · simp only [cutMatrix, or_comm (a := y = v), hJ.1.apply x y]
  · unfold cutMatrix
    split_ifs
    exacts [le_rfl, hJ.2 x y hxy]

omit [Fintype X] in
theorem condField_update (J : Matrix X X ℝ) (v : X) (g : X → ℝ) (a c : ℝ) : condField J v (update g v c) a = condField J v g a := by
  funext x
  by_cases hx : x = v <;> simp [condField, hx]

/-- The exponent of a field with the value `a` at `v`. -/
private theorem ferroExponent_update {J : Matrix X X ℝ} (hJ : J.IsSymm) (v : X) (g φ : X → ℝ) (a : ℝ) :
    ferroExponent J g (update φ v a) = J v v * (a * a) / 2 + a * g v + ferroExponent (cutMatrix J v) (condField J v g a) φ := by
  have h1 : ∑ x, J x v * update φ v a x = J v v * a + ∑ x, if x = v then 0 else J x v * φ x := by
    rw [← Fintype.sum_ite_eq' v fun _ => J v v * a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = v
    · subst hx; simp
    · simp [hx]
  have h2 : ∑ x, ∑ y, J x y * update φ v a x * update φ v a y =
      (∑ x, ∑ y, cutMatrix J v x y * φ x * φ y) + 2 * a * (∑ x, J x v * update φ v a x) - J v v * (a * a) := by
    have h3 (x y : X) : J x y * update φ v a x * update φ v a y = cutMatrix J v x y * φ x * φ y + (if x = v then a * (J y v * update φ v a y) else 0) +
        (if y = v then a * (J x v * update φ v a x) else 0) - if x = v then (if y = v then J v v * (a * a) else 0) else 0 := by
      by_cases hx : x = v <;> by_cases hy : y = v
      · subst hx; subst hy; simp [cutMatrix]; ring
      · subst hx; simp [cutMatrix, hy, hJ.apply x y]; ring
      · subst hy; simp [cutMatrix, hx]; ring
      · simp [cutMatrix, hx, hy]
    simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [← Finset.mul_sum, Finset.sum_ite_irrel]
    ring
  have h4 : ∑ x, g x * update φ v a x = a * g v + ∑ x, if x = v then 0 else g x * φ x := by
    rw [← Fintype.sum_ite_eq' v fun _ => a * g v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = v
    · subst hx; simp [mul_comm]
    · simp [hx]
  have h5 : ∑ x, condField J v g a x * φ x = (∑ x, if x = v then 0 else g x * φ x) + a * ∑ x, if x = v then 0 else J x v * φ x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = v <;> simp [condField, hx]
    ring
  rw [ferroExponent, ferroExponent, h2, h1, h4, h5]
  ring

omit [Fintype X] in
private theorem signField_update (s : X → ℤˣ) (v : X) (u : ℤˣ) : signField 1 (update s v u) = update (signField 1 s) v ((u : ℤ) : ℝ) := by
  funext x
  by_cases hx : x = v
  · subst hx; simp [signField_one_apply]
  · simp [signField_one_apply, hx]

private theorem signWeight_update {J : Matrix X X ℝ} (hJ : J.IsSymm) (g : X → ℝ) (v : X) (s : X → ℤˣ) (u : ℤˣ) :
    signWeight 1 J g (update s v u) =
      Real.exp (J v v / 2) * (Real.exp (((u : ℤ) : ℝ) * g v) * signWeight 1 (cutMatrix J v) (condField J v g ((u : ℤ) : ℝ)) s) := by
  rw [signWeight, signField_update, ferroExponent_update hJ, sign_mul_self, mul_one, Real.exp_add, Real.exp_add, mul_assoc, signWeight]

/-- Twice a sum over sign vectors, by the two values of the sign at `v`. -/
private theorem two_mul_sum_sign (v : X) (f : (X → ℤˣ) → ℝ) : 2 * ∑ s, f s = ∑ s, f (update s v 1) + ∑ s, f (update s v (-1)) := by
  have hinv : Involutive fun s : X → ℤˣ => update s v (-s v) := fun s => by simp
  have h : ∑ s, f (update s v (-s v)) = ∑ s, f s := Equiv.sum_comp hinv.toPerm f
  rw [two_mul]
  nth_rewrite 2 [← h]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Int.units_eq_one_or (s v) with hv | hv
  · have : update s v 1 = s := by rw [← hv, update_eq_self]
    rw [hv, this]
  · have : update s v (-1) = s := by rw [← hv, update_eq_self]
    rw [hv, neg_neg, this, add_comm]

/-- The effective field at `v` of the other signs. It does not depend on `g v`. -/
def effField (J : Matrix X X ℝ) (v : X) (g : X → ℝ) : ℝ :=
  Real.log (signZ (cutMatrix J v) (condField J v g 1) / signZ (cutMatrix J v) (condField J v g (-1))) / 2

theorem effField_update (J : Matrix X X ℝ) (v : X) (g : X → ℝ) (c : ℝ) : effField J v (update g v c) = effField J v g := by
  rw [effField, condField_update, condField_update, effField]

private theorem tanh_add_half_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : ℝ) :
    Real.tanh (a + Real.log (p / q) / 2) = (Real.exp a * p - Real.exp (-a) * q) / (Real.exp a * p + Real.exp (-a) * q) := by
  have hr : Real.exp (Real.log (p / q) / 2) * Real.exp (Real.log (p / q) / 2) * q = p := by
    rw [← Real.exp_add, add_halves, Real.exp_log (div_pos hp hq), div_mul_cancel₀ _ hq.ne']
  have hrp := Real.exp_pos (Real.log (p / q) / 2)
  rw [Real.tanh_eq, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log (p / q) / 2)]
  generalize Real.exp (Real.log (p / q) / 2) = r at hr hrp
  subst hr
  have h1 := Real.exp_pos a
  have h2 := Real.exp_pos (-a)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp

variable {J : Matrix X X ℝ}

private theorem two_mul_signZ (hJ : J.IsSymm) (g : X → ℝ) (v : X) :
    2 * signZ J g = Real.exp (J v v / 2) * (Real.exp (g v) * signZ (cutMatrix J v) (condField J v g 1) +
      Real.exp (-g v) * signZ (cutMatrix J v) (condField J v g (-1))) := by
  rw [signZ, two_mul_sum_sign v]
  simp only [signWeight_update hJ, ← Finset.mul_sum, signZ]
  simp [mul_add]

private theorem two_mul_signN_self (hJ : J.IsSymm) (g : X → ℝ) (v : X) :
    2 * signN J g v = Real.exp (J v v / 2) * (Real.exp (g v) * signZ (cutMatrix J v) (condField J v g 1) -
      Real.exp (-g v) * signZ (cutMatrix J v) (condField J v g (-1))) := by
  rw [signN, two_mul_sum_sign v]
  simp only [signWeight_update hJ, signField_update, update_self, ← Finset.mul_sum, ← Finset.sum_mul, signZ]
  simp [mul_add, sub_eq_add_neg]

private theorem two_mul_signN (hJ : J.IsSymm) (g : X → ℝ) {o v : X} (hov : o ≠ v) :
    2 * signN J g o = Real.exp (J v v / 2) * (Real.exp (g v) * signN (cutMatrix J v) (condField J v g 1) o +
      Real.exp (-g v) * signN (cutMatrix J v) (condField J v g (-1)) o) := by
  rw [signN, two_mul_sum_sign v]
  simp only [signWeight_update hJ, signField_update, update_of_ne hov, mul_assoc, ← Finset.mul_sum, signN]
  simp [mul_add]

/-- The mean at `v` is the hyperbolic tangent of the field at `v` plus the effective field of the other signs. -/
theorem signMean_self (hJ : J.IsSymm) (g : X → ℝ) (v : X) : signMean J g v = Real.tanh (g v + effField J v g) := by
  rw [effField, tanh_add_half_log (signZ_pos _ _) (signZ_pos _ _), signMean, ← mul_div_mul_left _ _ (two_ne_zero' ℝ), two_mul_signZ hJ g v,
    two_mul_signN_self hJ, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The mean at `o ≠ v` by the two conditional means and the mean at `v`. -/
theorem signMean_of_ne (hJ : J.IsSymm) (g : X → ℝ) {o v : X} (hov : o ≠ v) :
    signMean J g o = (signMean (cutMatrix J v) (condField J v g 1) o + signMean (cutMatrix J v) (condField J v g (-1)) o) / 2 +
      (signMean (cutMatrix J v) (condField J v g 1) o - signMean (cutMatrix J v) (condField J v g (-1)) o) / 2 *
        Real.tanh (g v + effField J v g) := by
  have hp := signZ_pos (cutMatrix J v) (condField J v g 1)
  have hq := signZ_pos (cutMatrix J v) (condField J v g (-1))
  rw [effField, tanh_add_half_log hp hq, signMean, ← mul_div_mul_left _ _ (two_ne_zero' ℝ), two_mul_signZ hJ g v,
    two_mul_signN hJ g hov, mul_div_mul_left _ _ (Real.exp_pos _).ne', signMean, signMean]
  have h1 := Real.exp_pos (g v)
  have h2 := Real.exp_pos (-g v)
  have h3 : 0 < Real.exp (g v) * signZ (cutMatrix J v) (condField J v g 1) + Real.exp (-g v) * signZ (cutMatrix J v) (condField J v g (-1)) := by
    positivity
  generalize signZ (cutMatrix J v) (condField J v g 1) = p at *
  generalize signZ (cutMatrix J v) (condField J v g (-1)) = q at *
  field_simp
  ring

/-- The conditional mean at `o` is larger if the sign at `v` is `1` (FKG). -/
theorem condMean_neg_le (hJ : IsFerromagnetic J) (g : X → ℝ) (o v : X) :
    signMean (cutMatrix J v) (condField J v g (-1)) o ≤ signMean (cutMatrix J v) (condField J v g 1) o := by
  refine signMean_mono (isFerromagnetic_cutMatrix hJ v) (fun x => ?_) o
  by_cases hx : x = v
  · simp [condField, hx]
  · have := hJ.2 x v hx
    simp only [condField, hx, ite_false]
    linarith only [this]

end Phi44Eps.Proofs.DSS
