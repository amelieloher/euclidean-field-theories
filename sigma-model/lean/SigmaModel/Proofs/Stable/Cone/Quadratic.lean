module

public import SigmaModel.Defs.Stable.Polynomials
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Ring

/-!
# Calculus of homogeneous rotor quadratics

Polarization and second derivatives for the cone, wave and collision bounds
in L6466–L6468 and L6481–L6488.
-/

public section

open MvPolynomial

namespace SigmaModel
namespace RotorCone

private theorem quadraticInduction {σ : Type*} {P : MvPolynomial σ ℝ → Prop}
    {G : MvPolynomial σ ℝ} (hG : G.IsHomogeneous 2) (hzero : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q))
    (hterm : ∀ c : ℝ, ∀ a b : σ, P (C c * X a * X b)) : P G := by
  classical
  have hsum (s : Finset (σ →₀ ℕ)) :
      (∀ m ∈ s, P (monomial m (G.coeff m))) →
        P (∑ m ∈ s, monomial m (G.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert a s ha ih =>
      intro hall
      rw [Finset.sum_insert ha]
      exact hadd _ _ (hall _ (Finset.mem_insert_self _ _))
        (ih fun m hm => hall _ (Finset.mem_insert_of_mem hm))
  conv => arg 1; rw [G.as_sum]
  apply hsum
  intro m hm
  have hcard : m.toMultiset.card = 2 := by
    rw [Finsupp.card_toMultiset, Finsupp.sum]
    exact (hG.degree_eq_sum_deg_support hm).symm
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
  have hexp : m = Finsupp.single a 1 + Finsupp.single b 1 := by
    change m.toMultiset = ({a} : Multiset σ) + {b} at hab
    have he := congrArg Multiset.toFinsupp hab
    simpa only [Finsupp.toMultiset_toFinsupp, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton] using he
  rw [hexp, monomial_add_single, pow_one, ← C_mul_X_pow_eq_monomial, pow_one]
  exact hterm _ _ _

/-- A homogeneous real quadratic is the diagonal of a symmetric bilinear form. -/
theorem exists_bilinear {σ : Type*} {G : MvPolynomial σ ℝ} (hG : G.IsHomogeneous 2) :
    ∃ B : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ,
      (∀ x y, B x y = B y x) ∧ ∀ x, B x x = eval x G := by
  apply quadraticInduction hG
  · exact ⟨0, fun _ _ => rfl, by simp⟩
  · intro p q hp hq
    obtain ⟨Bp, hps, hpd⟩ := hp
    obtain ⟨Bq, hqs, hqd⟩ := hq
    refine ⟨Bp + Bq, fun x y => ?_, fun x => ?_⟩
    · simp only [LinearMap.add_apply, hps x y, hqs x y]
    · simp only [LinearMap.add_apply, hpd, hqd, map_add]
  · intro c a b
    let B : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x y => c * (x a * y b + x b * y a) / 2)
        (by intros; simp only [Pi.add_apply]; ring)
        (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (by intros; simp only [Pi.add_apply]; ring)
        (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    refine ⟨B, fun x y => ?_, fun x => ?_⟩
    · change c * (x a * y b + x b * y a) / 2 = c * (y a * x b + y b * x a) / 2
      ring
    · change c * (x a * x b + x b * x a) / 2 = _
      simp only [map_mul, eval_C, eval_X]
      ring

/-- The bilinear form is recovered by the stated polarization formula. -/
theorem polar_eq {V : Type*} {d : ℕ} {G : RotorPoly V d}
    {B : ((V × Fin (d + 1)) → ℝ) →ₗ[ℝ] ((V × Fin (d + 1)) → ℝ) →ₗ[ℝ] ℝ}
    (hs : ∀ x y, B x y = B y x) (hd : ∀ x, B x x = eval x G) (x y) :
    rotorPolar G x y = B x y := by
  simp only [rotorPolar, ← hd, map_add, LinearMap.add_apply, hs y x]
  ring

private theorem secondPartial_term {σ : Type*} [DecidableEq σ] (c : ℝ) (a b i j : σ) :
    eval 0 (pderiv i (pderiv j (C c * X a * X b))) =
      c * (((Pi.single i 1 : σ → ℝ) a) * ((Pi.single j 1 : σ → ℝ) b) +
        ((Pi.single j 1 : σ → ℝ) a) * ((Pi.single i 1 : σ → ℝ) b)) := by
  simp only [pderiv_mul, pderiv_C, zero_mul, zero_add, Derivation.map_add,
    pderiv_X, Pi.single_apply]
  split_ifs <;> simp [mul_add]

private theorem secondPartial_polar {σ : Type*} [DecidableEq σ]
    {G : MvPolynomial σ ℝ} (hG : G.IsHomogeneous 2) (i j : σ) :
    eval 0 (pderiv i (pderiv j G)) =
      eval (Pi.single i 1 + Pi.single j 1) G -
        eval (Pi.single i 1) G - eval (Pi.single j 1) G := by
  apply quadraticInduction hG
  · simp
  · intro p q hp hq
    simp only [map_add, hp, hq]
    ring
  · intro c a b
    rw [secondPartial_term]
    simp only [map_mul, eval_C, eval_X, Pi.add_apply]
    ring

/-- The Hessian of a homogeneous quadratic is twice its polarized form. -/
theorem secondPartial_eq {σ : Type*} [DecidableEq σ] {G : MvPolynomial σ ℝ}
    (hG : G.IsHomogeneous 2) {B : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) →ₗ[ℝ] ℝ}
    (hs : ∀ x y, B x y = B y x) (hd : ∀ x, B x x = eval x G) (i j : σ) :
    eval 0 (pderiv i (pderiv j G)) = 2 * B (Pi.single i 1) (Pi.single j 1) := by
  rw [secondPartial_polar hG]
  simp only [← hd, map_add, LinearMap.add_apply, hs (Pi.single j 1) (Pi.single i 1)]
  ring

/-- The second derivative in a sum of coordinate directions. -/
theorem sum_secondPartial {σ ι : Type*} [DecidableEq σ] {G : MvPolynomial σ ℝ}
    (hG : G.IsHomogeneous 2) (S : Finset ι) (f : ι → σ) :
    (∑ i ∈ S, ∑ j ∈ S, eval 0 (pderiv (f i) (pderiv (f j) G))) =
      2 * eval (∑ i ∈ S, Pi.single (f i) 1) G := by
  obtain ⟨B, hs, hd⟩ := exists_bilinear hG
  simp only [secondPartial_eq hG hs hd, ← Finset.mul_sum, ← hd, map_sum,
    LinearMap.sum_apply]
  rw [Finset.sum_comm]

/-- At zero, mixed second partials of a homogeneous quadratic are symmetric. -/
theorem secondPartial_swap {σ : Type*} [DecidableEq σ] {G : MvPolynomial σ ℝ}
    (hG : G.IsHomogeneous 2) (i j : σ) :
    eval 0 (pderiv i (pderiv j G)) = eval 0 (pderiv j (pderiv i G)) := by
  rw [secondPartial_polar hG, secondPartial_polar hG, add_comm (Pi.single i 1)]
  ring

end RotorCone
end SigmaModel
