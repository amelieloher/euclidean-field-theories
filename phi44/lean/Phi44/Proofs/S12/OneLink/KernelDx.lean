module

public import Phi44.Proofs.S12.OneLink.Elim
public import Phi44.Proofs.S12.OneLink.KernelErr
import Mathlib.Tactic.Linarith

/-!
# The kernel sum of the bound on `∂_x 𝒥` (Lemma 12.1)

`oneLink_K2z`: for `κ > 0` there is `M > 0` (independent of the side) with, for nonnegative weights `a_ζ` and centres `p₂(ζ)`,
`∑_{x'} ∑_{u'} ∑_z ∑_w e^{-κ|x'-x|} e^{-κ|u'-u|} e^{-κ|z-p₁|} e^{-κ|w-x'|} e^{-κ|w-u'|} e^{-κ|w-z|} ∑_ζ a_ζ e^{-κ|w-p₂(ζ)|}
≤ M ∑_ζ a_ζ e^{-(κ/12)(|u-p₁| + |x-p₁| + |p₁-p₂(ζ)|)}`.
The sums over `x'`, `u'`, `z` are bounded for fixed `w` (`oneLink_star2`), and the sum over `w` by `oneLink_elim`.
-/

open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

theorem oneLink_sum4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (F : A → B → C → D → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ c, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm

/-- The sums over `x'`, `u'`, `z` for a weight `T(w)` of the remaining variable. -/
public theorem oneLink_K2gen {κ : ℝ} (hκ : 0 < κ) {N : ℕ} [NeZero N] (x u p₁ : TorusSite N)
    (T : TorusSite N → ℝ) (hT : ∀ w, 0 ≤ T w) :
    ∑ x' : TorusSite N, ∑ u' : TorusSite N, ∑ z : TorusSite N, ∑ w : TorusSite N,
        Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist z p₁) *
          Real.exp (-κ * torusDist w x') * Real.exp (-κ * torusDist w u') * Real.exp (-κ * torusDist w z) * T w ≤
      (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2)) *
        ∑ w : TorusSite N, Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
          Real.exp (-(κ / 2) * torusDist p₁ w) * T w := by
  rw [oneLink_sum4]
  have mpos := coerciveExpMass_pos (show 0 < κ / 2 by positivity)
  have hS : ∀ (c w : TorusSite N), ∑ x' : TorusSite N, Real.exp (-κ * torusDist x' c) * Real.exp (-κ * torusDist w x') ≤
      coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist c w) := by
    intro c w
    calc _ = ∑ x' : TorusSite N, Real.exp (-κ * torusDist x' c) * Real.exp (-κ * torusDist x' w) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [coercive_dist_comm w x']
      _ ≤ _ := oneLink_star2 hκ c w
  have hZ : ∀ w : TorusSite N, ∑ z : TorusSite N, Real.exp (-κ * torusDist z p₁) * Real.exp (-κ * torusDist w z) ≤
      coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist p₁ w) := hS p₁
  have hxuz : ∀ w : TorusSite N, ∑ z : TorusSite N, ∑ x' : TorusSite N, ∑ u' : TorusSite N,
      Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist z p₁) *
        Real.exp (-κ * torusDist w x') * Real.exp (-κ * torusDist w u') * Real.exp (-κ * torusDist w z) * T w ≤
      (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2)) *
        (Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
          Real.exp (-(κ / 2) * torusDist p₁ w) * T w) := by
    intro w
    have e1 : ∀ z : TorusSite N, ∑ x' : TorusSite N, ∑ u' : TorusSite N,
        Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist z p₁) *
          Real.exp (-κ * torusDist w x') * Real.exp (-κ * torusDist w u') * Real.exp (-κ * torusDist w z) * T w =
        (Real.exp (-κ * torusDist z p₁) * Real.exp (-κ * torusDist w z) * T w) *
          ((∑ x' : TorusSite N, Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist w x')) *
            (∑ u' : TorusSite N, Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist w u'))) := by
      intro z
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      ring
    have hxn : 0 ≤ ∑ x' : TorusSite N, Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist w x') :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hun : 0 ≤ ∑ u' : TorusSite N, Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist w u') :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hzn : 0 ≤ ∑ z : TorusSite N, Real.exp (-κ * torusDist z p₁) * Real.exp (-κ * torusDist w z) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hTw := hT w
    calc _ = ∑ z : TorusSite N, (Real.exp (-κ * torusDist z p₁) * Real.exp (-κ * torusDist w z) * T w) *
          ((∑ x' : TorusSite N, Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist w x')) *
            (∑ u' : TorusSite N, Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist w u'))) :=
          Finset.sum_congr rfl fun z _ => e1 z
      _ = (∑ z : TorusSite N, Real.exp (-κ * torusDist z p₁) * Real.exp (-κ * torusDist w z)) * T w *
          ((∑ x' : TorusSite N, Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist w x')) *
            (∑ u' : TorusSite N, Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist w u'))) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist p₁ w)) * T w *
          ((coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist x w)) *
            (coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist u w))) := by
          have h1 := hS x w
          have h2 := hS u w
          have h3 := hZ w
          have h4 := mul_le_mul h1 h2 hun (mul_nonneg mpos.le (Real.exp_nonneg _))
          exact mul_le_mul (mul_le_mul_of_nonneg_right h3 hTw) h4 (mul_nonneg hxn hun)
            (mul_nonneg (mul_nonneg mpos.le (Real.exp_nonneg _)) hTw)
      _ = _ := by ring
  calc _ ≤ ∑ w : TorusSite N, (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2)) *
        (Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
          Real.exp (-(κ / 2) * torusDist p₁ w) * T w) :=
        Finset.sum_le_sum fun w _ => hxuz w
    _ = _ := by rw [Finset.mul_sum]

public theorem oneLink_K2z {κ : ℝ} (hκ : 0 < κ) :
    ∃ M > (0 : ℝ), ∀ {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] (x u p₁ : TorusSite N) (p₂ : ι → TorusSite N)
      (a : ι → ℝ), (∀ i, 0 ≤ a i) →
      ∑ x' : TorusSite N, ∑ u' : TorusSite N, ∑ z : TorusSite N, ∑ w : TorusSite N,
        Real.exp (-κ * torusDist x' x) * Real.exp (-κ * torusDist u' u) * Real.exp (-κ * torusDist z p₁) *
          Real.exp (-κ * torusDist w x') * Real.exp (-κ * torusDist w u') * Real.exp (-κ * torusDist w z) *
          ∑ i, a i * Real.exp (-κ * torusDist w (p₂ i)) ≤
        M * ∑ i, a i * Real.exp (-(κ / 12) * (torusDist u p₁ + torusDist x p₁ + torusDist p₁ (p₂ i))) := by
  have m1 := coerciveExpMass_pos (show 0 < κ / 2 by positivity)
  have m2 := coerciveExpMass_pos (show 0 < κ / 2 / 2 by positivity)
  refine ⟨coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2) *
    coerciveExpMass (κ / 2 / 2), by positivity, fun {N} _ {ι} _ x u p₁ p₂ a ha => ?_⟩
  have hT0 : ∀ w : TorusSite N, 0 ≤ ∑ i, a i * Real.exp (-κ * torusDist w (p₂ i)) := fun w =>
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (Real.exp_nonneg _)
  refine (oneLink_K2gen hκ x u p₁ _ hT0).trans ?_
  -- the sum over `w`, centre by centre
  have hper : ∀ i : ι, ∑ w : TorusSite N, Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
      Real.exp (-(κ / 2) * torusDist p₁ w) * Real.exp (-κ * torusDist w (p₂ i)) ≤
      coerciveExpMass (κ / 2 / 2) * Real.exp (-(κ / 2 / 2) *
        ((torusDist u p₁ + torusDist x p₁ + torusDist p₁ (p₂ i)) / 3)) := by
    intro i
    have hT : ∀ w : TorusSite N, 0 ≤ torusDist x w + torusDist u w + torusDist p₁ w := fun w => by
      have := coercive_dist_nonneg x w; have := coercive_dist_nonneg u w; have := coercive_dist_nonneg p₁ w; linarith
    have hD : ∀ w : TorusSite N, (torusDist u p₁ + torusDist x p₁ + torusDist p₁ (p₂ i)) / 3 ≤
        torusDist w (p₂ i) + (torusDist x w + torusDist u w + torusDist p₁ w) := by
      intro w
      have a1 := coercive_dist_triangle u w p₁
      have a2 := coercive_dist_triangle x w p₁
      have a3 := coercive_dist_triangle p₁ w (p₂ i)
      have a4 := coercive_dist_comm p₁ w
      have a5 := coercive_dist_nonneg w (p₂ i)
      have a6 := coercive_dist_nonneg x w
      have a7 := coercive_dist_nonneg u w
      have a8 := coercive_dist_nonneg p₁ w
      linarith
    exact oneLink_elim (κ := κ / 2) (by positivity) (p₂ i)
      ((torusDist u p₁ + torusDist x p₁ + torusDist p₁ (p₂ i)) / 3)
      (fun w => Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
          Real.exp (-(κ / 2) * torusDist p₁ w) * Real.exp (-κ * torusDist w (p₂ i)))
      (fun w => torusDist x w + torusDist u w + torusDist p₁ w) hT hD (fun w => by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hκ.le (coercive_dist_nonneg w (p₂ i))])
  have hsw : ∑ w : TorusSite N, Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
        Real.exp (-(κ / 2) * torusDist p₁ w) * ∑ i, a i * Real.exp (-κ * torusDist w (p₂ i)) =
      ∑ i, a i * ∑ w : TorusSite N, Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
        Real.exp (-(κ / 2) * torusDist p₁ w) * Real.exp (-κ * torusDist w (p₂ i)) :=
    oneLink_pull_a (fun w => Real.exp (-(κ / 2) * torusDist x w) * Real.exp (-(κ / 2) * torusDist u w) *
        Real.exp (-(κ / 2) * torusDist p₁ w)) a (fun w i => Real.exp (-κ * torusDist w (p₂ i)))
  rw [hsw]
  calc _ ≤ (coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2) * coerciveExpMass (κ / 2)) *
        ∑ i, a i * (coerciveExpMass (κ / 2 / 2) * Real.exp (-(κ / 2 / 2) *
          ((torusDist u p₁ + torusDist x p₁ + torusDist p₁ (p₂ i)) / 3))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hper i) (ha i)) (by positivity)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : -(κ / 2 / 2) * ((torusDist u p₁ + torusDist x p₁ + torusDist p₁ (p₂ i)) / 3) =
            -(κ / 12) * (torusDist u p₁ + torusDist x p₁ + torusDist p₁ (p₂ i)) := by ring
        rw [this]; ring

end Phi44.Proofs
