module

public import Phi44.Defs.S8a.Symbols
public import Phi44.Defs.P1.LatticeOps
import Phi44.Proofs.S8b.Coef.LatticeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted exponential sums on shortest representatives

A torus displacement sum is bounded by the corresponding lattice sum.
Absorbing a fixed polynomial weight leaves the expected fourth power of
the fine scale (paper lines 2150 and 2156).
-/

open Finset Real

namespace Phi44.Proofs

/-- Polynomially weighted exponential sum over torus displacements using
their shortest representatives. -/
public theorem coef_torus_exp_moment {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (L : ℝ), 1 ≤ L →
      ∑ z : TorusSite N, (1 + siteNorm (torusLift z) / L) ^ p *
        exp (-a * (siteNorm (torusLift z) / L)) ≤ C * L ^ 4 := by
  obtain ⟨B, hB, hsum⟩ := coef_lattice_exp_sum (half_pos ha)
  let c := (p.factorial : ℝ) / (a / 2) ^ p * exp (a / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * B, by positivity, ?_⟩
  intro N _ L hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let E (z : Site) := exp (-(a / 2) * (siteNorm z / L))
  have hdom (z : Site) : (1 + siteNorm z / L) ^ p * exp (-a * (siteNorm z / L)) ≤ c * E z := by
    let d := siteNorm z / L
    have hd : 0 ≤ d := div_nonneg (sqrt_nonneg _) hL₀.le
    have hf : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
    have hp := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp (a / 2 * (1 + d)) (by positivity) p)
    have hpoly : (1 + d) ^ p ≤ c * exp (a / 2 * d) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos ha) _),
        mul_comm _ ((a / 2) ^ p), ← mul_pow, mul_assoc, ← exp_add]
      simpa only [mul_add, mul_one, mul_comm (p.factorial : ℝ)] using hp
    refine (mul_le_mul_of_nonneg_right hpoly (exp_nonneg (-a * d))).trans_eq ?_
    change c * exp (a / 2 * d) * exp (-a * d) = c * exp (-(a / 2) * d)
    rw [mul_assoc, ← exp_add, show a / 2 * d + -a * d = -(a / 2) * d by ring]
  have hpow : L ^ 4 * L⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hL₀.ne', one_pow]
  have he (z : Site) : L ^ 4 * (L⁻¹ ^ 4 * E z) = E z := by rw [← mul_assoc, hpow, one_mul]
  have hnorm := (hsum L hL).1
  have hEs : Summable E := (hnorm.mul_left (L ^ 4)).congr he
  have hE : ∑' z, E z ≤ L ^ 4 * B := by
    calc
      _ = ∑' z : Site, L ^ 4 * (L⁻¹ ^ 4 * E z) := tsum_congr fun z => (he z).symm
      _ = L ^ 4 * ∑' z : Site, L⁻¹ ^ 4 * E z := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum L hL).2 (by positivity)
  have hinj : Function.Injective (torusLift (N := N)) := by
    intro x y h
    funext j
    exact ZMod.injective_valMinAbs (congrFun h j)
  calc
    _ ≤ ∑ z : TorusSite N, c * E (torusLift z) := sum_le_sum fun z _ => hdom (torusLift z)
    _ = c * ∑ z : TorusSite N, E (torusLift z) := by rw [mul_sum]
    _ ≤ c * (∑' z, E z) := mul_le_mul_of_nonneg_left
      (by simpa only [tsum_fintype, Function.comp_apply] using
        tsum_comp_le_tsum_of_inj hEs (fun _ => exp_nonneg _) hinj) hc.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE hc.le).trans_eq (by ring)

end Phi44.Proofs
