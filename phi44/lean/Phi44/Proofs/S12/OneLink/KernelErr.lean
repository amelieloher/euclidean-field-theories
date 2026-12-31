module

public import Phi44.Proofs.S12.OneLink.Elim
import Mathlib.Tactic.Linarith

/-!
# The kernel sum of the error bound (Lemma 12.1)

`oneLink_K1`: for `κ > 0` there is `M > 0` (independent of the side) such that for all sites `u, p₁, p₂`
`∑_{I'} e^{-κ|u-I'|} ∑_x e^{-κ|x-p₁|} ∑_w e^{-κ|w-I'|} e^{-κ|w-x|} e^{-κ|w-p₂|} ≤ M e^{-(κ/32)(|u-p₁| + |p₁-p₂|)}`.
The sum is bounded by eliminating `w`, `x`, `I'` in this order (`oneLink_star3`, `oneLink_elim`, `oneLink_star2`).
-/

open Finset

namespace Phi44.Proofs

/-- Pulling a weighted sum outwards. -/
public theorem oneLink_pull_a {α ι : Type*} [Fintype α] [Fintype ι] (p : α → ℝ) (a : ι → ℝ) (h : α → ι → ℝ) :
    ∑ x, p x * ∑ i, a i * h x i = ∑ i, a i * ∑ x, p x * h x i := by
  calc ∑ x, p x * ∑ i, a i * h x i = ∑ x, ∑ i, a i * (p x * h x i) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∑ x, a i * (p x * h x i) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

public theorem oneLink_K1 {κ : ℝ} (hκ : 0 < κ) :
    ∃ M > (0 : ℝ), ∀ {N : ℕ} [NeZero N] (u p₁ p₂ : TorusSite N),
      ∑ I' : TorusSite N, Real.exp (-κ * torusDist u I') *
        ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
          ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
            Real.exp (-κ * torusDist w p₂) ≤
        M * Real.exp (-(κ / 32) * (torusDist u p₁ + torusDist p₁ p₂)) := by
  have m1 := coerciveExpMass_pos (show 0 < κ / 2 by positivity)
  have m2 := coerciveExpMass_pos (show 0 < κ / 4 / 2 by positivity)
  have m3 := coerciveExpMass_pos (show 0 < κ / 16 / 2 by positivity)
  refine ⟨coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) * coerciveExpMass (κ / 16 / 2),
    by positivity, fun {N} _ u p₁ p₂ => ?_⟩
  -- the sum over `x`, after the sum over `w`
  have hx : ∀ I' : TorusSite N, ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
      ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
        Real.exp (-κ * torusDist w p₂) ≤
      coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) *
        Real.exp (-(κ / 16) * (torusDist I' p₁ + torusDist p₁ p₂)) := by
    intro I'
    have hT : ∀ x, 0 ≤ torusDist I' x + torusDist x p₂ := fun x =>
      add_nonneg (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _)
    have hD : ∀ x, (torusDist I' p₁ + torusDist p₁ p₂) / 2 ≤ torusDist x p₁ + (torusDist I' x + torusDist x p₂) := by
      intro x
      have a1 := coercive_dist_triangle I' x p₁
      have a2 := coercive_dist_triangle p₁ x p₂
      have a3 := coercive_dist_comm p₁ x
      have a4 := coercive_dist_nonneg x p₁
      have a5 := coercive_dist_nonneg I' x
      have a6 := coercive_dist_nonneg x p₂
      linarith
    have key := oneLink_elim (κ := κ / 4) (by positivity) p₁ ((torusDist I' p₁ + torusDist p₁ p₂) / 2)
      (fun x => Real.exp (-κ * torusDist x p₁) *
          Real.exp (-(κ / 4) * (torusDist I' x + torusDist I' p₂ + torusDist x p₂)))
      (fun x => torusDist I' x + torusDist x p₂) hT hD (fun x => by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hκ.le (coercive_dist_nonneg x p₁), mul_nonneg hκ.le (coercive_dist_nonneg I' p₂)])
    calc ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
          ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
            Real.exp (-κ * torusDist w p₂)
        ≤ ∑ x : TorusSite N, coerciveExpMass (κ / 2) * (Real.exp (-κ * torusDist x p₁) *
            Real.exp (-(κ / 4) * (torusDist I' x + torusDist I' p₂ + torusDist x p₂))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          calc _ ≤ Real.exp (-κ * torusDist x p₁) * (coerciveExpMass (κ / 2) *
                Real.exp (-(κ / 4) * (torusDist I' x + torusDist I' p₂ + torusDist x p₂))) :=
                mul_le_mul_of_nonneg_left (oneLink_star3 hκ I' x p₂) (Real.exp_nonneg _)
            _ = _ := by ring
      _ = coerciveExpMass (κ / 2) * ∑ x : TorusSite N, (Real.exp (-κ * torusDist x p₁) *
            Real.exp (-(κ / 4) * (torusDist I' x + torusDist I' p₂ + torusDist x p₂))) := by
          rw [Finset.mul_sum]
      _ ≤ coerciveExpMass (κ / 2) * (coerciveExpMass (κ / 4 / 2) *
            Real.exp (-(κ / 4 / 2) * ((torusDist I' p₁ + torusDist p₁ p₂) / 2))) :=
          mul_le_mul_of_nonneg_left key m1.le
      _ = _ := by
          have : -(κ / 4 / 2) * ((torusDist I' p₁ + torusDist p₁ p₂) / 2) =
              -(κ / 16) * (torusDist I' p₁ + torusDist p₁ p₂) := by ring
          rw [this]; ring
  -- the sum over `I'`
  calc ∑ I' : TorusSite N, Real.exp (-κ * torusDist u I') *
        ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
          ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
            Real.exp (-κ * torusDist w p₂)
      ≤ ∑ I' : TorusSite N, (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) *
          Real.exp (-(κ / 16) * torusDist p₁ p₂)) *
          (Real.exp (-(κ / 16) * torusDist I' u) * Real.exp (-(κ / 16) * torusDist I' p₁)) := by
        refine Finset.sum_le_sum fun I' _ => ?_
        calc _ ≤ Real.exp (-κ * torusDist u I') * (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) *
              Real.exp (-(κ / 16) * (torusDist I' p₁ + torusDist p₁ p₂))) :=
              mul_le_mul_of_nonneg_left (hx I') (Real.exp_nonneg _)
          _ ≤ (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) *
              Real.exp (-(κ / 16) * torusDist p₁ p₂)) *
              (Real.exp (-(κ / 16) * torusDist I' u) * Real.exp (-(κ / 16) * torusDist I' p₁)) := by
              have e1 : Real.exp (-κ * torusDist u I') ≤ Real.exp (-(κ / 16) * torusDist I' u) :=
                Real.exp_le_exp.mpr (by
                  rw [coercive_dist_comm I' u]
                  nlinarith [mul_nonneg hκ.le (coercive_dist_nonneg u I')])
              have e2 : Real.exp (-(κ / 16) * (torusDist I' p₁ + torusDist p₁ p₂)) =
                  Real.exp (-(κ / 16) * torusDist I' p₁) * Real.exp (-(κ / 16) * torusDist p₁ p₂) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [e2]
              have e3 := Real.exp_nonneg (-(κ / 16) * torusDist I' p₁)
              have e4 := Real.exp_nonneg (-(κ / 16) * torusDist p₁ p₂)
              have e5 := Real.exp_nonneg (-(κ / 16) * torusDist I' u)
              have e6 : 0 ≤ coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) := by positivity
              calc Real.exp (-κ * torusDist u I') * (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) *
                    (Real.exp (-(κ / 16) * torusDist I' p₁) * Real.exp (-(κ / 16) * torusDist p₁ p₂)))
                  ≤ Real.exp (-(κ / 16) * torusDist I' u) * (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) *
                    (Real.exp (-(κ / 16) * torusDist I' p₁) * Real.exp (-(κ / 16) * torusDist p₁ p₂))) :=
                    mul_le_mul_of_nonneg_right e1 (by positivity)
                _ = _ := by ring
    _ = (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) * Real.exp (-(κ / 16) * torusDist p₁ p₂)) *
          ∑ I' : TorusSite N, Real.exp (-(κ / 16) * torusDist I' u) * Real.exp (-(κ / 16) * torusDist I' p₁) := by
        rw [Finset.mul_sum]
    _ ≤ (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) * Real.exp (-(κ / 16) * torusDist p₁ p₂)) *
          (coerciveExpMass (κ / 16 / 2) * Real.exp (-(κ / 16 / 2) * torusDist u p₁)) :=
        mul_le_mul_of_nonneg_left (oneLink_star2 (by positivity) u p₁) (by positivity)
    _ ≤ _ := by
        have e1 : Real.exp (-(κ / 16) * torusDist p₁ p₂) ≤ Real.exp (-(κ / 32) * torusDist p₁ p₂) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hκ.le (coercive_dist_nonneg p₁ p₂)])
        have e2 : Real.exp (-(κ / 16 / 2) * torusDist u p₁) = Real.exp (-(κ / 32) * torusDist u p₁) := by
          congr 1; ring
        have e3 : Real.exp (-(κ / 32) * (torusDist u p₁ + torusDist p₁ p₂)) =
            Real.exp (-(κ / 32) * torusDist u p₁) * Real.exp (-(κ / 32) * torusDist p₁ p₂) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e2, e3]
        have e4 : 0 ≤ coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) * coerciveExpMass (κ / 16 / 2) := by
          positivity
        calc (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) * Real.exp (-(κ / 16) * torusDist p₁ p₂)) *
              (coerciveExpMass (κ / 16 / 2) * Real.exp (-(κ / 32) * torusDist u p₁))
            = (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) * coerciveExpMass (κ / 16 / 2)) *
              (Real.exp (-(κ / 16) * torusDist p₁ p₂) * Real.exp (-(κ / 32) * torusDist u p₁)) := by ring
          _ ≤ (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 4 / 2) * coerciveExpMass (κ / 16 / 2)) *
              (Real.exp (-(κ / 32) * torusDist p₁ p₂) * Real.exp (-(κ / 32) * torusDist u p₁)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 (Real.exp_nonneg _)) e4
          _ = _ := by ring

/-- `oneLink_K1` with a weighted sum of centres in the innermost sum. -/
public theorem oneLink_K1z {κ : ℝ} (hκ : 0 < κ) :
    ∃ M > (0 : ℝ), ∀ {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] (u p₁ : TorusSite N) (p₂ : ι → TorusSite N)
      (a : ι → ℝ), (∀ i, 0 ≤ a i) →
      ∑ I' : TorusSite N, Real.exp (-κ * torusDist u I') *
        ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
          ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
            ∑ i, a i * Real.exp (-κ * torusDist w (p₂ i)) ≤
        M * ∑ i, a i * Real.exp (-(κ / 32) * (torusDist u p₁ + torusDist p₁ (p₂ i))) := by
  obtain ⟨M, hM, hK⟩ := oneLink_K1 hκ
  refine ⟨M, hM, fun {N} _ {ι} _ u p₁ p₂ a ha => ?_⟩
  calc ∑ I' : TorusSite N, Real.exp (-κ * torusDist u I') *
        ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
          ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
            ∑ i, a i * Real.exp (-κ * torusDist w (p₂ i))
      = ∑ i, a i * ∑ I' : TorusSite N, Real.exp (-κ * torusDist u I') *
        ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
          ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
            Real.exp (-κ * torusDist w (p₂ i)) := by
        have h3 : ∀ I' x : TorusSite N, ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') *
            Real.exp (-κ * torusDist w x) * ∑ i, a i * Real.exp (-κ * torusDist w (p₂ i)) =
            ∑ i, a i * ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
              Real.exp (-κ * torusDist w (p₂ i)) := fun I' x =>
          oneLink_pull_a (fun w => Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x)) a
            (fun w i => Real.exp (-κ * torusDist w (p₂ i)))
        have h2 : ∀ I' : TorusSite N, ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
            ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
              ∑ i, a i * Real.exp (-κ * torusDist w (p₂ i)) =
            ∑ i, a i * ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
              ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
                Real.exp (-κ * torusDist w (p₂ i)) := by
          intro I'
          simp_rw [h3]
          exact oneLink_pull_a (fun x => Real.exp (-κ * torusDist x p₁)) a
            (fun x i => ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
              Real.exp (-κ * torusDist w (p₂ i)))
        simp_rw [h2]
        exact oneLink_pull_a (fun I' => Real.exp (-κ * torusDist u I')) a
          (fun I' i => ∑ x : TorusSite N, Real.exp (-κ * torusDist x p₁) *
            ∑ w : TorusSite N, Real.exp (-κ * torusDist w I') * Real.exp (-κ * torusDist w x) *
              Real.exp (-κ * torusDist w (p₂ i)))
    _ ≤ ∑ i, a i * (M * Real.exp (-(κ / 32) * (torusDist u p₁ + torusDist p₁ (p₂ i)))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hK u p₁ (p₂ i)) (ha i)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

end Phi44.Proofs
