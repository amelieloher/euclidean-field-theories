module

public import Phi44.Proofs.S1314.Cubic.MomentumBands

/-!
# A thin momentum tail away from the origin

If one momentum is small and the pair is outside a larger ball, the
other two propagators are uniformly bounded. Counting the unrestricted
grid index and summing the remaining propagator gives line 4859.
-/

open Finset

namespace Phi44.Proofs

private theorem cubic_two_large_of_first_small {N : ℕ} [NeZero N] (p q : TorusSite N)
    {r R : ℕ} (hRr : 2 * (r + 1) < R) (hp : cubicGridRadius p ≤ r)
    (hQ : R ≤ cubicPairRadius p q) :
    R ≤ 2 * cubicLegRadius q ∧ R ≤ 2 * cubicLegRadius (-p - q) := by
  have h₁ := cubicGridRadius_add_le (-p) (-q)
  rw [← sub_eq_add_neg, cubicGridRadius_neg p, cubicGridRadius_neg q] at h₁
  have h₂ := cubicGridRadius_add_le p (-p - q)
  rw [show p + (-p - q) = -q by abel, cubicGridRadius_neg q] at h₂
  unfold cubicPairRadius cubicLegRadius at *
  omega

private theorem cubic_grid_weight_two_large {N : ℕ} [NeZero N] {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (S : TorusSite N → ℝ)
    (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (r R : ℕ) (hRr : 2 * (r + 1) < R) (p q : TorusSite N)
    (hp : cubicGridRadius p ≤ r) (hQ : R ≤ cubicPairRadius p q) :
    let T := a * ((R : ℝ) / (2 * N)) ^ 2
    cubicGridWeight S u p q ≤ (T⁻¹ ^ 2 / u ^ 2) * (S p)⁻¹ := by
  intro T
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hT : 0 < T := by dsimp [T]; positivity
  have hSp (p : TorusSite N) : 0 < S p := by
    have hh : (0 : ℝ) < cubicLegRadius p := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact (by positivity : 0 < a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans_le (hS p)
  have hlarge (x : TorusSite N) (hx : R ≤ 2 * cubicLegRadius x) : T ≤ S x := by
    have hx' : (R : ℝ) / 2 ≤ cubicLegRadius x := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      rw [mul_comm]
      exact_mod_cast hx
    have he : T = a * ((R : ℝ) / 2) ^ 2 / (N : ℝ) ^ 2 := by dsimp [T]; ring
    rw [he]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' 2) ha.le) (by positivity)).trans (hS x)
  obtain ⟨hq, hz⟩ := cubic_two_large_of_first_small p q hRr hp hQ
  have hq' := (inv_le_inv₀ (hSp q) hT).mpr (hlarge q hq)
  have hz' := (inv_le_inv₀ (hSp (-p - q)) hT).mpr (hlarge _ hz)
  have hd : u ≤ u + S p + S q + S (-p - q) := by linarith only [hSp p, hSp q, hSp (-p - q)]
  calc
    _ = ((S q)⁻¹ * (S (-p - q))⁻¹ / (u + S p + S q + S (-p - q)) ^ 2) * (S p)⁻¹ := by
      unfold cubicGridWeight
      ring
    _ ≤ _ := by
      rw [pow_two T⁻¹]
      exact mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right
          (mul_le_mul hq' hz' (inv_nonneg.mpr (hSp _).le) (inv_nonneg.mpr hT.le))
          (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hT.le) (inv_nonneg.mpr hT.le))
            (by positivity) (pow_le_pow_left₀ hu.le hd 2)))
        (inv_nonneg.mpr (hSp p).le)

private theorem cubic_thin_weight_symm {N : ℕ} [NeZero N] (S : TorusSite N → ℝ) (u : ℝ)
    (p q : TorusSite N) :
    cubicGridWeight S u p q = cubicGridWeight S u q p ∧
    cubicGridWeight S u p q = cubicGridWeight S u (-p - q) q := by
  unfold cubicGridWeight
  constructor
  · rw [show -p - q = -q - p by abel]
    ring
  · rw [show -(-p - q) - q = p by abel]
    ring

private theorem cubic_thin_radius_symm {N : ℕ} [NeZero N] (p q : TorusSite N) :
    cubicPairRadius p q = cubicPairRadius q p ∧
    cubicPairRadius p q = cubicPairRadius (-p - q) q := by
  unfold cubicPairRadius
  constructor
  · rw [show -p - q = -q - p by abel]
    omega
  · rw [show -(-p - q) - q = p by abel]
    omega

/-- The thin tail contribution is quadratic in the small cutoff
including one grid spacing, with the larger cutoff kept positive. -/
public theorem cubic_momentum_thin_tail {N : ℕ} [NeZero N] {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) (S : TorusSite N → ℝ)
    (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (F : TorusSite N → TorusSite N → ℝ) (hF : ∀ p q, F p q ≤ cubicGridWeight S u p q)
    (r R : ℕ) (hRr : 2 * (r + 1) < R) :
    let T := a * ((R : ℝ) / (2 * N)) ^ 2
    (∑ p, ∑ q, if R ≤ cubicPairRadius p q ∧
      (cubicGridRadius p ≤ r ∨ cubicGridRadius q ≤ r ∨ cubicGridRadius (-p - q) ≤ r)
      then F p q else 0) / (N : ℝ) ^ 8 ≤
      (192 / a) * (T⁻¹ ^ 2 / u ^ 2) * (((r : ℝ) + 1) / N) ^ 2 := by
  classical
  intro T
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hA (p : TorusSite N) : 0 < a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    have hh : (0 : ℝ) < cubicLegRadius p := Nat.cast_pos.mpr (Nat.succ_pos _)
    positivity
  let V (p : TorusSite N) := if cubicGridRadius p ≤ r then (S p)⁻¹ else 0
  let C := T⁻¹ ^ 2 / u ^ 2
  have hV p : 0 ≤ V p := by
    dsimp [V]
    split_ifs
    · exact inv_nonneg.mpr ((hA p).trans_le (hS p)).le
    · rfl
  have hp p q (hp : cubicGridRadius p ≤ r) (hQ : R ≤ cubicPairRadius p q) :
      cubicGridWeight S u p q ≤ C * V p := by
    simpa only [V, hp, ite_true, C, T] using cubic_grid_weight_two_large ha hu S hS r R hRr p q hp hQ
  have hpt (p q : TorusSite N) : (if R ≤ cubicPairRadius p q ∧
        (cubicGridRadius p ≤ r ∨ cubicGridRadius q ≤ r ∨ cubicGridRadius (-p - q) ≤ r)
        then F p q else 0) ≤ C * (V p + V q + V (-p - q)) := by
    have hC : 0 ≤ C := by dsimp [C]; positivity
    split_ifs with h
    · refine (hF p q).trans ?_
      rcases h.2 with he | he | he
      · exact (hp p q he h.1).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hV q, hV (-p - q)]) hC)
      · rw [(cubic_thin_weight_symm S u p q).1]
        exact (hp q p he (by simpa only [← (cubic_thin_radius_symm p q).1] using h.1)).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hV p, hV (-p - q)]) hC)
      · rw [(cubic_thin_weight_symm S u p q).2]
        exact (hp (-p - q) q he (by simpa only [← (cubic_thin_radius_symm p q).2] using h.1)).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hV p, hV q]) hC)
    · exact mul_nonneg hC (add_nonneg (add_nonneg (hV _) (hV _)) (hV _))
  refine (div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun q _ => hpt p q)
    (by positivity)).trans ?_
  have hCard : Fintype.card (TorusSite N) = N ^ 4 := by
    simp [TorusSite]
  have hshift (p : TorusSite N) : (∑ q, V (-p - q)) = ∑ q, V q := by
    let e : TorusSite N ≃ TorusSite N := {
      toFun := fun q => -p - q
      invFun := fun q => -p - q
      left_inv := fun q => by change -p - (-p - q) = q; abel
      right_inv := fun q => by change -p - (-p - q) = q; abel }
    exact e.sum_comp V
  have hsum : (∑ p, ∑ q, (V p + V q + V (-p - q))) = (3 * (N : ℝ) ^ 4) * ∑ p, V p := by
    simp only [sum_add_distrib, hshift, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hCard, Nat.cast_pow]
    ring
  have hbound : (∑ p, V p) ≤ ((N : ℝ) ^ 2 / a) * (64 * ((r : ℝ) + 1) ^ 2) := by
    simp only [V, ← sum_filter]
    refine (sum_le_sum (g := fun p => ((N : ℝ) ^ 2 / a) *
      (((cubicGridRadius p : ℝ) + 1) ^ 2)⁻¹) fun p _ => ?_).trans ?_
    · refine ((inv_le_inv₀ ((hA p).trans_le (hS p)) (hA p)).mpr (hS p)).trans_eq ?_
      have hpr : 0 < (cubicGridRadius p : ℝ) + 1 := by positivity
      simp only [cubicLegRadius, Nat.cast_add, Nat.cast_one]
      field_simp [ha.ne', hN.ne', hpr.ne']
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cubic_grid_cov_ball (N := N) r) (by positivity)
  simp only [← mul_sum, hsum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbound (by positivity)) (by dsimp [C]; positivity))
    (by positivity)).trans_eq ?_
  dsimp only [C]
  field_simp [ha.ne', hN.ne']
  ring

end Phi44.Proofs
