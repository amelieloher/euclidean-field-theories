module

public import Phi44.Proofs.S7.Coercive.Multiplier
public import Phi44.Proofs.S7.Coercive.Forms
public import Phi44.Statements.S7.WeightedLaplacianBound
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-! # Summation bounds for the conjugation errors at paper lines 995–1000. -/

open Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

@[expose] public noncomputable def coercivePolyConst (r : ℝ) : ℝ := 120 * (2 / r) ^ 5 * exp (r / 2)

private theorem polyConst_pos {r : ℝ} (hr : 0 < r) : 0 < coercivePolyConst r := by
  unfold coercivePolyConst
  positivity

private theorem poly_exp_tail {r a d R : ℝ} (hr : 0 < r) (ha : a ≤ r / 4)
    (hd : 0 ≤ d) (hdR : d ≤ R) :
    exp (-r * R) * (exp (a * d) * (1 + d) ^ 5) ≤
      coercivePolyConst r * exp (-(r / 4) * R) := by
  have hR : 0 ≤ R := hd.trans hdR
  have hpoly : (1 + R) ^ 5 ≤ coercivePolyConst r * exp (r / 2 * R) := by
    have h := pow_div_factorial_le_exp (x := r / 2 * (1 + R)) (by positivity) 5
    norm_num at h
    calc
      _ = (120 * (2 / r) ^ 5) * ((r / 2 * (1 + R)) ^ 5 / 120) := by
        field_simp [hr.ne']
      _ ≤ (120 * (2 / r) ^ 5) * exp (r / 2 * (1 + R)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        rw [coercivePolyConst, mul_assoc (120 * (2 / r) ^ 5), ← exp_add]
        congr 2
        ring
  have hex : a * d ≤ r / 4 * R :=
    (mul_le_mul_of_nonneg_right ha hd).trans (mul_le_mul_of_nonneg_left hdR (by positivity))
  calc
    _ ≤ exp (-r * R) * (exp (r / 4 * R) * (1 + R) ^ 5) := by gcongr
    _ ≤ exp (-r * R) * (exp (r / 4 * R) * (coercivePolyConst r * exp (r / 2 * R))) := by gcongr
    _ = _ := by
      calc
        _ = coercivePolyConst r * (exp (-r * R) * exp (r / 4 * R) * exp (r / 2 * R)) := by ring
        _ = _ := by rw [← exp_add, ← exp_add]; congr 2; ring

private theorem env_pair (r : ℝ) (w : TorusField N) (x y : TorusSite N) :
    env r w ![x, y] = ∑ u, w u * exp (-r * (torusDist u x + torusDist u y)) := by
  simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

public theorem coercive_env_one_le {r : ℝ} (hr : 0 < r) (x y : TorusSite N) :
    env r 1 ![x, y] ≤ coerciveExpMass (r / 2) * exp (-(r / 2) * torusDist x y) := by
  rw [env_pair]
  calc
    _ ≤ ∑ u, exp (-(r / 2) * torusDist x u) * exp (-(r / 2) * torusDist x y) := by
      apply sum_le_sum
      intro u _
      rw [Pi.one_apply, one_mul, ← exp_add, torusDist_comm x u]
      apply exp_le_exp.mpr
      have h := coercive_dist_triangle x u y
      rw [torusDist_comm x u] at h
      nlinarith only [mul_le_mul_of_nonneg_left h hr.le,
        mul_nonneg hr.le (coercive_dist_nonneg u y)]
    _ ≤ _ := by rw [← sum_mul]; gcongr; exact coercive_sum_exp _ (by positivity) x

/-- The uniform coefficient obtained by summing the exponential tail in the reference estimate. -/
@[expose] public noncomputable def coerciveReferenceCost (r : ℝ) : ℝ :=
  coercivePolyConst r * coerciveExpMass (r / 4)

public theorem coerciveReferenceCost_pos {r : ℝ} (hr : 0 < r) :
    0 < coerciveReferenceCost r :=
  mul_pos (polyConst_pos hr) (coerciveExpMass_pos (by positivity))

/-- The coefficient of the size of the perturbation in the multiplier estimate. -/
@[expose] public noncomputable def coercivePerturbCost (b : ℕ) (r : ℝ) : ℝ :=
  coerciveExpMass (r / 2) * (1 + b) * coerciveExpMass (r / 4)

public theorem coercivePerturbCost_pos (b : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < coercivePerturbCost b r := by
  have h1 := coerciveExpMass_pos (show 0 < r / 2 by positivity)
  have h2 := coerciveExpMass_pos (show 0 < r / 4 by positivity)
  unfold coercivePerturbCost
  positivity

public theorem coercive_reference_row {b : ℕ} (hb : 0 < b) {r r' c s ε M : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hc : c / b ≤ r / 4) (hc' : c / b ≤ r' / 4)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (o : TorusSite N) (ψ : TorusField N)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ c * torusDist x y / b)
    (S R : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hR : ∀ x y, |R x y| ≤ M * exp (-r * torusDist x y))
    (hS : ∀ x y, |S x y - R x y| ≤ ε * env r' 1 ![x, y]) (x : TorusSite N) :
    let φ := coerciveExponent b o ψ s
    ∑ y, |S x y| * (cosh (φ x - φ y) - 1) ≤
      M * coerciveReferenceCost r * ((c / b) ^ 2 + s ^ 2 / (1 + torusDist x o) ^ 2) +
      ε * coercivePerturbCost b r' := by
  intro φ
  let k := (c / b) ^ 2 + s ^ 2 / (1 + torusDist x o) ^ 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have href (y : TorusSite N) : |R x y| * (cosh (φ x - φ y) - 1) ≤
      (M * coercivePolyConst r * k) * exp (-(r / 4) * torusDist x y) := by
    let d := torusDist x y
    calc
      _ ≤ (M * exp (-r * d)) * ((exp (c / b * d) * (1 + d) ^ 5) * k) := by
        apply mul_le_mul (hR x y) (coercive_pair_cost hb hs hs1 o ψ hψ x y)
        · exact sub_nonneg.mpr (one_le_cosh _)
        · positivity
      _ = M * k * (exp (-r * d) * (exp (c / b * d) * (1 + d) ^ 5)) := by ring
      _ ≤ M * k * (coercivePolyConst r * exp (-(r / 4) * d)) :=
        mul_le_mul_of_nonneg_left (poly_exp_tail hr hc (coercive_dist_nonneg x y) le_rfl)
          (mul_nonneg hM hk)
      _ = _ := by ring
  have hpert (y : TorusSite N) : |S x y - R x y| * (cosh (φ x - φ y) - 1) ≤
      (ε * coerciveExpMass (r' / 2) * (1 + b)) * exp (-(r' / 4) * torusDist x y) := by
    let d := torusDist x y
    have hd : 0 ≤ d := coercive_dist_nonneg x y
    have hprod : exp (-(r' / 2) * d) * exp (c / b * d) ≤ exp (-(r' / 4) * d) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hc' hd])
    calc
      _ ≤ (ε * (coerciveExpMass (r' / 2) * exp (-(r' / 2) * d))) *
          ((1 + b) * exp (c / b * d)) := by
        have := coerciveExpMass_pos (show 0 < r' / 2 by positivity)
        exact mul_le_mul ((hS x y).trans
            (mul_le_mul_of_nonneg_left (coercive_env_one_le hr' x y) hε))
          (coercive_pair_cost_coarse hs hs1 o ψ hψ x y) (sub_nonneg.mpr (one_le_cosh _))
          (by positivity)
      _ = (ε * coerciveExpMass (r' / 2) * (1 + b)) *
          (exp (-(r' / 2) * d) * exp (c / b * d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by
        have := coerciveExpMass_pos (show 0 < r' / 2 by positivity)
        positivity)
  calc
    _ ≤ ∑ y, ((M * coercivePolyConst r * k) * exp (-(r / 4) * torusDist x y) +
          (ε * coerciveExpMass (r' / 2) * (1 + b)) * exp (-(r' / 4) * torusDist x y)) := by
      refine sum_le_sum fun y _ => ?_
      calc
        _ ≤ (|R x y| + |S x y - R x y|) * (cosh (φ x - φ y) - 1) := by
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (one_le_cosh _))
          simpa only [add_sub_cancel, add_comm, sub_add_cancel] using
            (abs_add_le (S x y - R x y) (R x y))
        _ ≤ _ := by rw [add_mul]; exact add_le_add (href y) (hpert y)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (coercive_sum_exp (r / 4) (by positivity) x)
        (show 0 ≤ M * coercivePolyConst r * k by have := polyConst_pos hr; positivity)
      have h2 := mul_le_mul_of_nonneg_left (coercive_sum_exp (r' / 4) (by positivity) x)
        (show 0 ≤ ε * coerciveExpMass (r' / 2) * (1 + b) by
          have := coerciveExpMass_pos (show 0 < r' / 2 by positivity)
          positivity)
      exact (add_le_add h1 h2).trans_eq (by unfold coerciveReferenceCost coercivePerturbCost; ring)

private theorem anchored_sum {q : ℝ} (hq : 0 < q) (L : ℝ)
    (hL : ∀ (f : TorusField N), -coerciveQ (weightedLaplacian q 1) f ≤ L * coerciveQ (-laplacian N) f)
    (w f : TorusField N) (hw : IsWeight w) :
    ∑ x, f x ^ 2 * ∑ u, w u * exp (-q * torusDist u x) ≤
      2 * coerciveExpMass q * coerciveQ (diagonal w) f + 2 * L * coerciveQ (-laplacian N) f := by
  have hdiff : ∑ u, ∑ x, exp (-q * torusDist u x) * (f x - f u) ^ 2 ≤
      L * coerciveQ (-laplacian N) f := by
    have h := hL f
    rw [coerciveQ, weightedLaplacian_form, neg_neg] at h
    simp only [Pi.one_apply, one_mul] at h
    exact (le_of_eq (sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring)).trans h
  calc
    _ = ∑ u, ∑ x, (w u * exp (-q * torusDist u x)) * f x ^ 2 := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ u, ∑ x, (2 * w u * f u ^ 2 * exp (-q * torusDist u x) +
        2 * (exp (-q * torusDist u x) * (f x - f u) ^ 2)) := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro x _
      have h : f x ^ 2 ≤ 2 * f u ^ 2 + 2 * (f x - f u) ^ 2 := by
        nlinarith only [sq_nonneg (f x - 2 * f u)]
      have h₁ := mul_le_mul_of_nonneg_left h
        (mul_nonneg (hw u).1 (exp_nonneg (-q * torusDist u x)))
      have h₂ := mul_le_mul_of_nonneg_right (hw u).2
        (show 0 ≤ 2 * exp (-q * torusDist u x) * (f x - f u) ^ 2 by positivity)
      nlinarith only [h₁, h₂]
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum]
      have h₁ : ∑ u, 2 * w u * f u ^ 2 * ∑ x, exp (-q * torusDist u x) ≤
          2 * coerciveExpMass q * coerciveQ (diagonal w) f := by
        rw [coercive_qdiag, mul_sum]
        apply sum_le_sum
        intro u _
        have h := mul_le_mul_of_nonneg_left (coercive_sum_exp q hq u)
          (show 0 ≤ 2 * w u * f u ^ 2 by have := (hw u).1; positivity)
        exact h.trans_eq (by ring)
      exact add_le_add h₁ ((mul_le_mul_of_nonneg_left hdiff (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq
        (mul_assoc 2 L _).symm)

/-- The weighted exponential envelope has an error controlled by the three terms at line 999. -/
public theorem coercive_curvature_cost {b : ℕ} (hb : 0 < b) {r c s Λ L : ℝ}
    (hr : 0 < r) (hc : c / b ≤ r / 4) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hΛ : 0 ≤ Λ)
    (o : TorusSite N) (ψ : TorusField N)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ c * torusDist x y / b)
    (hL : ∀ (f : TorusField N), -coerciveQ (weightedLaplacian (r / 4) 1) f ≤
      L * coerciveQ (-laplacian N) f)
    (D : Matrix (TorusSite N) (TorusSite N) ℝ) (w : TorusField N) (hw : IsWeight w)
    (hD : ∀ x y, |D x y| ≤ Λ * env r w ![x, y]) (f : TorusField N) :
    let φ := coerciveExponent b o ψ s
    ∑ x, f x ^ 2 * ∑ y, |D x y| * (cosh (φ x - φ y) - 1) ≤
      (Λ * coerciveReferenceCost r) *
        ((c / b) ^ 2 * (2 * coerciveExpMass (r / 4) * coerciveQ (diagonal w) f +
          2 * L * coerciveQ (-laplacian N) f) +
          s ^ 2 * coerciveExpMass (r / 4) * coerciveHardy o f) := by
  intro φ
  let q := r / 4
  let k (x : TorusSite N) := (c / b) ^ 2 + s ^ 2 / (1 + torusDist x o) ^ 2
  let a (x : TorusSite N) := ∑ u, w u * exp (-q * torusDist u x)
  have hq : 0 < q := by dsimp [q]; positivity
  have hk (x) : 0 ≤ k x := by dsimp [k]; positivity
  have ha' (x) : a x ≤ coerciveExpMass q := by
    calc
      _ ≤ ∑ u, exp (-q * torusDist x u) := by
        apply sum_le_sum
        intro u _
        rw [torusDist_comm x u]
        exact mul_le_of_le_one_left (exp_nonneg _) (hw u).2
      _ ≤ _ := coercive_sum_exp q hq x
  have row_bound (x : TorusSite N) :
      ∑ y, |D x y| * (cosh (φ x - φ y) - 1) ≤
        (Λ * coerciveReferenceCost r) * (k x * a x) := by
    have hx (y : TorusSite N) :
        |D x y| * (cosh (φ x - φ y) - 1) ≤
          (Λ * k x * coercivePolyConst r) *
            ∑ u, w u * exp (-q * torusDist u x) * exp (-q * torusDist u y) := by
      let d := torusDist x y
      let p := exp (c / b * d) * (1 + d) ^ 5
      calc
        _ ≤ (Λ * env r w ![x, y]) * (p * k x) :=
          mul_le_mul (hD x y) (coercive_pair_cost hb hs hs1 o ψ hψ x y)
            (sub_nonneg.mpr (one_le_cosh _)) (by
              rw [env_pair]
              exact mul_nonneg hΛ (sum_nonneg fun u _ => mul_nonneg (hw u).1 (exp_nonneg _)))
        _ = Λ * k x * ∑ u, w u * (exp (-r * (torusDist u x + torusDist u y)) * p) := by
          rw [env_pair, mul_assoc, sum_mul, mul_sum, mul_sum]
          exact sum_congr rfl fun u _ => by ring
        _ ≤ Λ * k x * ∑ u, w u * (coercivePolyConst r *
            exp (-(r / 4) * (torusDist u x + torusDist u y))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (mul_nonneg hΛ (hk x))
          have h := coercive_dist_triangle x u y
          rw [torusDist_comm x u] at h
          exact mul_le_mul_of_nonneg_left (poly_exp_tail hr hc (coercive_dist_nonneg x y) h) (hw u).1
        _ = _ := by
          rw [mul_sum, mul_sum]
          apply sum_congr rfl
          intro u _
          rw [show -(r / 4) * (torusDist u x + torusDist u y) =
            -q * torusDist u x + -q * torusDist u y by dsimp [q]; ring, exp_add]
          ring
    have hsums : (∑ y, ∑ u, w u * exp (-q * torusDist u x) * exp (-q * torusDist u y)) ≤
        a x * coerciveExpMass q := by
      rw [sum_comm, sum_mul]
      simp_rw [← mul_sum]
      exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (coercive_sum_exp q hq u)
        (mul_nonneg (hw u).1 (exp_nonneg _))
    calc
      _ ≤ ∑ y, (Λ * k x * coercivePolyConst r) *
          ∑ u, w u * exp (-q * torusDist u x) * exp (-q * torusDist u y) :=
        sum_le_sum fun y _ => hx y
      _ ≤ (Λ * k x * coercivePolyConst r) * (a x * coerciveExpMass q) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hsums (by have := polyConst_pos hr; positivity)
      _ = _ := by dsimp [coerciveReferenceCost, q]; ring
  have hK : 0 ≤ Λ * coerciveReferenceCost r :=
    mul_nonneg hΛ (coerciveReferenceCost_pos hr).le
  have hpoint : (∑ x, f x ^ 2 * (k x * a x)) =
      (c / b) ^ 2 * (∑ x, f x ^ 2 * a x) +
      s ^ 2 * ∑ x, (f x ^ 2 / (1 + torusDist x o) ^ 2) * a x := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by dsimp [k]; ring
  calc
    _ ≤ ∑ x, f x ^ 2 * ((Λ * coerciveReferenceCost r) * (k x * a x)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (row_bound x) (sq_nonneg _)
    _ = (Λ * coerciveReferenceCost r) * (∑ x, f x ^ 2 * (k x * a x)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [hpoint]
      apply mul_le_mul_of_nonneg_left _ hK
      refine add_le_add (mul_le_mul_of_nonneg_left (anchored_sum hq L hL w f hw) (sq_nonneg _)) ?_
      rw [mul_assoc (s ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [coerciveHardy, mul_sum]
      exact sum_le_sum fun x _ =>
        (mul_le_mul_of_nonneg_left (ha' x) (by positivity)).trans_eq (mul_comm _ _)

end Phi44.Proofs
