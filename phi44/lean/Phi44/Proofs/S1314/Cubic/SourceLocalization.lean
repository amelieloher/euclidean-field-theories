module

public import Phi44.Proofs.S1314.Cubic.WickSource
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.BlockGeometry

/-!
# Exponential localization of the cubic source kernel

The product of the three conditional-mean rows yields decay in both
relative coordinates. The fine-site sum pays exactly four powers of
the block width, as used in lines 4796–4800.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

@[expose] public noncomputable def cubicRelativeWeight {N : ℕ} (p : TorusSite N × TorusSite N × TorusSite N) : ℝ :=
  torusDist p.1 p.2.1 + torusDist p.1 p.2.2

public theorem cubic_fine_exp_mass {L s : ℕ} [NeZero L] [NeZero s] {c : ℝ}
    (hc : 0 < c) (x : TorusSite L) :
    ∑ y, Real.exp (-(c / (2 * s)) * torusDist x y) ≤ (2 * (1 + 8 / c)) ^ 4 * (s : ℝ) ^ 4 := by
  let w := c / (2 * (s : ℝ))
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hw : 0 < w := by dsimp [w]; positivity
  have h := coercive_sum_exp w hw x
  let a := w / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have he : Real.exp (-a) ≤ (1 + a)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp a)
  have hh : (1 - Real.exp (-a))⁻¹ ≤ 1 + a⁻¹ := by
    have hpos : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    have hcomp : a / (1 + a) ≤ 1 - Real.exp (-a) := by
      calc
        _ = 1 - (1 + a)⁻¹ := by field_simp [show 1 + a ≠ 0 by positivity]; ring
        _ ≤ _ := sub_le_sub_left he _
    refine (inv_anti₀ (by positivity) hcomp).trans_eq ?_
    field_simp [ha.ne']
    ring
  have hae : a⁻¹ = 8 * (s : ℝ) / c := by dsimp [a, w]; field_simp; ring
  have hlin : 1 + a⁻¹ ≤ (1 + 8 / c) * (s : ℝ) := by
    rw [hae]
    calc
      _ ≤ (s : ℝ) + 8 * (s : ℝ) / c := add_le_add_left hs₁ _
      _ = _ := by ring
  refine h.trans ?_
  unfold coerciveExpMass
  change (2 * (1 - Real.exp (-a))⁻¹) ^ 4 ≤ _
  have hpos : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  calc
    _ ≤ (2 * ((1 + 8 / c) * (s : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (1 - Real.exp (-a))⁻¹)
        (mul_le_mul_of_nonneg_left (hh.trans hlin) (by norm_num)) 4
    _ = _ := by ring

public theorem cubic_scale_dist_lower {s N : ℕ} [NeZero s] [NeZero N] (x y : TorusSite N) :
    (s : ℝ) * torusDist x y ≤ 2 * torusDist (scaleSite s x) (scaleSite s y) := by
  calc
    _ ≤ (s : ℝ) * (torusDist1 x y : ℝ) :=
      mul_le_mul_of_nonneg_left (torusDist_le_dist1 x y) (by positivity)
    _ = (torusDist1 (scaleSite s x) (scaleSite s y) : ℝ) := by rw [torusDist1_scaleSite, Nat.cast_mul]
    _ ≤ _ := torusDist1_le_two_dist _ _

/-- Uniform exponential bound on the source kernel. The power `N⁻²`
is the wave normalization and the block width cancels from the bound. -/
public theorem cubic_sourceKernel_localized {s N : ℕ} [NeZero s] [NeZero N] {c K W : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ)
    (hJ : ∀ x y, |J x y| ≤ K / (s : ℝ) * Real.exp (-c * torusDist x (scaleSite s y) / (s : ℝ)))
    (v : TorusSite (s * N) → ℝ) (hv : ∀ x, |v x| ≤ W / ((N : ℝ) ^ 2 * s))
    (p : TorusSite N × TorusSite N × TorusSite N) :
    |cubicSourceKernel J v p| ≤
      W * K ^ 3 * (2 * (1 + 8 / c)) ^ 4 / (N : ℝ) ^ 2 *
        Real.exp (-(c / 8) * cubicRelativeWeight p) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  let d (x : TorusSite (s * N)) (y : TorusSite N) := torusDist x (scaleSite s y) / (s : ℝ)
  let E := Real.exp (-(c / 8) * cubicRelativeWeight p)
  let B := W / ((N : ℝ) ^ 2 * s) * (K / (s : ℝ)) ^ 3
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd (x : TorusSite (s * N)) (y z : TorusSite N) : torusDist y z ≤ 2 * (d x y + d x z) := by
    have hi := cubic_scale_dist_lower (s := s) y z
    have ht := coercive_dist_triangle (scaleSite s y) x (scaleSite s z)
    rw [coercive_dist_comm (scaleSite s y) x] at ht
    dsimp [d]
    rw [← add_div, ← mul_div_assoc, le_div_iff₀ hs]
    linarith only [hi, ht]
  have hterm (x : TorusSite (s * N)) :
      |v x * cubicRankOne (J x) p| ≤
        (B * E) * Real.exp (-(c / (2 * s)) * torusDist (scaleSite s p.1) x) := by
    have hprod :
        |v x * cubicRankOne (J x) p| ≤ B *
          Real.exp (-c * (d x p.1 + d x p.2.1 + d x p.2.2)) := by
      unfold cubicRankOne
      rw [abs_mul, abs_mul, abs_mul]
      have h₁ (y : TorusSite N) : |J x y| ≤ K / (s : ℝ) * Real.exp (-c * d x y) := by
        simpa only [d, mul_div_assoc] using hJ x y
      calc
        _ ≤ (W / ((N : ℝ) ^ 2 * s)) * ((K / (s : ℝ) * Real.exp (-c * d x p.1)) *
          (K / (s : ℝ) * Real.exp (-c * d x p.2.1)) *
          (K / (s : ℝ) * Real.exp (-c * d x p.2.2))) := by gcongr <;> first | exact hv x | exact h₁ _
        _ = _ := by dsimp [B]; rw [mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
    refine hprod.trans ?_
    rw [show B * E * Real.exp (-(c / (2 * s)) * torusDist (scaleSite s p.1) x) =
        B * Real.exp (-(c / 8) * cubicRelativeWeight p +
          -(c / (2 * s)) * torusDist (scaleSite s p.1) x) by
        dsimp only [E]
        rw [mul_assoc, ← Real.exp_add]]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hm : cubicRelativeWeight p ≤ 4 * d x p.1 + 2 * d x p.2.1 + 2 * d x p.2.2 := by
      unfold cubicRelativeWeight
      linarith only [hd x p.1 p.2.1, hd x p.1 p.2.2]
    have hnon (y : TorusSite N) : 0 ≤ d x y :=
      div_nonneg (coercive_dist_nonneg _ _) hs.le
    change -c * (d x p.1 + d x p.2.1 + d x p.2.2) ≤ _ + _
    rw [coercive_dist_comm]
    have hthird : -(c / (2 * (s : ℝ))) * torusDist x (scaleSite s p.1) = -(c / 2) * d x p.1 := by
      dsimp [d]
      ring
    rw [hthird]
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ c / 8 by positivity),
      mul_nonneg hc.le (hnon p.2.1), mul_nonneg hc.le (hnon p.2.2)]
  unfold cubicSourceKernel
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hterm x).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (cubic_fine_exp_mass hc (scaleSite s p.1))
    (mul_nonneg hB hE)).trans_eq ?_
  dsimp only [B, E]
  field_simp [hs.ne', hN.ne', hc.ne']

end Phi44.Proofs
