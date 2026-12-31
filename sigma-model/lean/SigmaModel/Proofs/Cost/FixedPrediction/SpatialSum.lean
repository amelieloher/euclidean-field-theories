module

public import SigmaModel.Proofs.Cost.FixedPrediction.Counting
public import SigmaModel.Proofs.Cost.FixedPrediction.Crossings
public import SigmaModel.Proofs.Tools.TorusDist.Sums

/-! Summing the crossing estimate with an exponential displacement weight,
L4972–L4976 and L4983–L4986. -/

public section

open Classical

namespace SigmaModel.CostFixedPrediction

/-- Exponential rows have uniformly bounded second displacement moment. -/
theorem exponential_moment {a : ℝ} (ha : 0 < a) :
    ∃ S : ℝ, 0 < S ∧ ∀ {G : Type} [Fintype G] [AddCommGroup G] (T : Periods G),
      (∑ u : G, Real.exp (-a * (T.graphDist 0 u : ℝ)) *
        (1 + (T.graphDist 0 u : ℝ)) ^ 2) ≤ S := by
  obtain ⟨S, hS, hsum⟩ := Tools.sum_exp_dist (half_pos ha)
  let C := 2 + 4 / (a / 2) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C * S, by positivity, ?_⟩
  intro G _ _ T
  calc
    _ ≤ ∑ u : G, C * Real.exp (-(a / 2) * T.dist 0 u) := by
      apply Finset.sum_le_sum
      intro u _
      let d := (T.graphDist 0 u : ℝ)
      have hd : 0 ≤ d := by dsimp [d]; positivity
      have h := Real.pow_div_factorial_le_exp (a / 2 * d) (by positivity) 2
      norm_num [mul_pow] at h
      have hd2 : d ^ 2 ≤ (2 / (a / 2) ^ 2) * Real.exp (a / 2 * d) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity : 0 < (a / 2) ^ 2)).2
        nlinarith only [h]
      have hpoly : (1 + d) ^ 2 ≤ C * Real.exp (a / 2 * d) := by
        have he := Real.one_le_exp (show 0 ≤ a / 2 * d by positivity)
        dsimp [C]
        calc
          _ ≤ 2 + 2 * d ^ 2 := by nlinarith [sq_nonneg (d-1)]
          _ ≤ 2 * Real.exp (a / 2 * d) +
              2 * ((2 / (a / 2) ^ 2) * Real.exp (a / 2 * d)) := by
                exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hd2 (by norm_num))
          _ = _ := by ring
      calc
        Real.exp (-a * d) * (1 + d) ^ 2 ≤
            Real.exp (-a * d) * (C * Real.exp (a / 2 * d)) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
        _ = C * Real.exp (-(a / 2) * d) := by rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have hdist := Tools.dist_le_graphDist T 0 u
          nlinarith only [mul_le_mul_of_nonneg_left hdist (half_pos ha).le])) hC.le
    _ = C * ∑ u, Real.exp (-(a / 2) * T.dist 0 u) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum T 0) hC.le

variable {L J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ j, NeZero (t j)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L

/-- The counting norm for a translated crossing, pulled back through one
additional step of the ancestor map. -/
theorem crossing_counting (hL : 0 < L) (hX : (X).IsCompatible g J)
    (l h : ℕ) (hk : l + 1 + h ≤ J) (a : (X).Grp (l + 1 + h) → ℝ)
    (u : (X).Grp (l + 1)) :
    let E := (X).liftAncestor g (l + 1) h
    let e := (X).liftAncestor g l 1
    let d := ((X).per (l + 1)).graphDist 0 u
    Real.sqrt (∑ x, (if E (e x) ≠ E (e x + u) then
      a (E (e x)) + a (E (e x + u)) else 0) ^ 2) ≤
      4 * (L : ℝ) * (L : ℝ) ^ ((h + 1 : ℕ) / (2 : ℝ)) *
        (1 + (d : ℝ)) * Real.sqrt (∑ D, a D ^ 2) := by
  intro E e d
  have hc := crossing_square_sum E a u (4 * (L : ℝ) ^ h * d)
    (fun D => by exact_mod_cast (ancestor_crossings hL hX (l+1) h hk D u).1)
    (fun D => by exact_mod_cast (ancestor_crossings hL hX (l+1) h hk D u).2)
  have hsum := LiftBandFine.sum_ancestor hL hX l 1 (by omega)
    (fun y => (if E y ≠ E (y + u) then a (E y) + a (E (y + u)) else 0) ^ 2)
  change _ = _ at hsum
  rw [show (2 * 1 : ℕ) = 2 by decide] at hsum
  rw [show (∑ x, (if E (e x) ≠ E (e x + u) then
        a (E (e x)) + a (E (e x + u)) else 0) ^ 2) =
      (L : ℝ)^2 * ∑ y, (if E y ≠ E (y+u) then a (E y) + a (E (y+u)) else 0)^2
    from hsum]
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hs : 0 ≤ ∑ D, a D ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hp : ((L : ℝ) ^ ((h + 1 : ℕ) / (2 : ℝ))) ^ 2 = (L : ℝ) ^ (h + 1) := by
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num
    rw [← Nat.cast_succ, Real.rpow_natCast]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs, hp]
  calc
    _ ≤ (L : ℝ)^2 * (4 * (4 * (L : ℝ)^h * d) * ∑ D, a D ^ 2) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ ≤ _ := by
      rw [pow_succ]
      have hd : (d : ℝ) ≤ (1 + (d : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      calc
        _ = (4 : ℝ)^2 * L^2 * (L : ℝ)^h * d * ∑ D, a D^2 := by ring
        _ ≤ (4 : ℝ)^2 * L^2 * ((L : ℝ)^h * L) * (1 + (d : ℝ))^2 *
            ∑ D, a D^2 := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) hL₁

/-- Sum the displaced crossing contributions by the counting-norm triangle inequality. -/
theorem weighted_counting (hL : 0 < L) (hX : (X).IsCompatible g J)
    (l h : ℕ) (hk : l + 1 + h ≤ J) (a : (X).Grp (l + 1 + h) → ℝ)
    (w : (X).Grp (l + 1) → ℝ) (hw : ∀ u, 0 ≤ w u) (A S : ℝ)
    (hA : 0 ≤ A)
    (hsum : ∑ u, w u * (1 + (((X).per (l + 1)).graphDist 0 u : ℝ)) ≤ S)
    (v : (X).Grp l → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hpoint : ∀ x, v x ≤ A * ∑ u, w u *
      (if (X).liftAncestor g (l+1) h ((X).liftAncestor g l 1 x) ≠
          (X).liftAncestor g (l+1) h ((X).liftAncestor g l 1 x + u) then
        a ((X).liftAncestor g (l+1) h ((X).liftAncestor g l 1 x)) +
          a ((X).liftAncestor g (l+1) h ((X).liftAncestor g l 1 x + u)) else 0)) :
    Real.sqrt (∑ x, v x ^ 2) ≤
      A * (4 * (L : ℝ)) * S * (L : ℝ) ^ ((h+1 : ℕ) / (2 : ℝ)) *
        Real.sqrt (∑ D, a D ^ 2) := by
  let E := (X).liftAncestor g (l+1) h
  let e := (X).liftAncestor g l 1
  let f := fun (u : (X).Grp (l+1)) (x : (X).Grp l) =>
    if E (e x) ≠ E (e x + u) then a (E (e x)) + a (E (e x + u)) else 0
  let R := (L : ℝ) ^ ((h+1 : ℕ) / (2 : ℝ))
  let V := Real.sqrt (∑ D, a D ^ 2)
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  calc
    _ ≤ Real.sqrt (∑ x, (A * ∑ u, w u * f u x) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (hv x) (hpoint x) _
    _ = A * Real.sqrt (∑ x, (∑ u, w u * f u x) ^ 2) := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]
    _ ≤ A * ∑ u, w u * Real.sqrt (∑ x, f u x ^ 2) :=
      mul_le_mul_of_nonneg_left (counting_triangle w hw f) hA
    _ ≤ A * ∑ u, w u * (4 * (L : ℝ) * R *
        (1 + (((X).per (l + 1)).graphDist 0 u : ℝ)) * V) := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply Finset.sum_le_sum
      intro u _
      exact mul_le_mul_of_nonneg_left (crossing_counting hL hX l h hk a u) (hw u)
    _ = A * (4 * (L : ℝ)) * R * V *
        ∑ u, w u * (1 + (((X).per (l + 1)).graphDist 0 u : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ ≤ A * (4 * (L : ℝ)) * R * V * S :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp [R, V]; ring

end SigmaModel.CostFixedPrediction
