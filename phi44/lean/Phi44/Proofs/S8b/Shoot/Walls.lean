module

public import Phi44.Defs.S8b.BareDerivative
import Mathlib.Tactic.Linarith

/-! The wall recursion and the mass derivative in the induction for Lemma 8.14. -/

namespace Phi44.Proofs

open Set

/-- Under uniqueness at the next level, the existential wall test is the
preimage under the fitted coordinate on the previous wall set. -/
public theorem shooting_wallSet_succ {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g θ' A Cbar K' : ℝ} {n i j : ℕ} {S : Set ℝ} {ν r gm : ℕ → ℝ → ℝ}
    (hS : WallSet b Q M θ g n θ' i A Cbar K' j ⊆ S)
    (hu : UniqueFlowCoords b Q M θ g (schedAt b n θ') (j + 1) S)
    (hc : IsFlowCoords b Q M θ g (schedAt b n θ') (j + 1) S ν r gm) :
    WallSet b Q M θ g n θ' i A Cbar K' (j + 1) =
      WallSet b Q M θ g n θ' i A Cbar K' j ∩
        r (j + 1) ⁻¹' Icc
          (-(A * couplingScale g i * (b : ℝ) ^ (2 * (((j + 1 : ℕ) : ℤ) - i))) -
            K' * couplingScale g (j + 1) ^ 2)
          (K' * couplingScale g (j + 1) ^ 2) := by
  ext mass
  constructor
  · intro hm
    obtain ⟨hb, hw⟩ := hm
    have hj : mass ∈ WallSet b Q M θ g n θ' i A Cbar K' j :=
      ⟨hb, fun m h => hw m (h.trans (Nat.le_succ j))⟩
    obtain ⟨v, q, G, hcoords, hlo, hhi⟩ := hw (j + 1) le_rfl
    have he : (v, q, G) = (ν (j + 1) mass, r (j + 1) mass, gm (j + 1) mass) :=
      (hu (j + 1) le_rfl mass (hS hj)).unique hcoords
      (hc (j + 1) le_rfl mass (hS hj))
    have hr : q = r (j + 1) mass := congrArg (fun c : ℝ × ℝ × ℝ => c.2.1) he
    exact ⟨hj, hr ▸ hlo, hr ▸ hhi⟩
  · rintro ⟨hj, hlo, hhi⟩
    refine ⟨hj.1, fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with h | rfl
    · exact hj.2 m (Nat.le_of_lt_succ h)
    · exact ⟨ν _ mass, r _ mass, gm _ mass, hc _ le_rfl mass (hS hj), hlo, hhi⟩

/-- The factor on the old walls dominates the one-step mass error, with the
allowance propagated exactly by the scale factor (paper line 2308). -/
public theorem shooting_endpoint_crossing {B a u v K E rL rU : ℝ}
    (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u) (hK : 0 ≤ K)
    (hmargin : E < (B - 1) * K)
    (hL : |rL - B * (-a - K * u ^ 2)| ≤ E * u ^ 2)
    (hU : |rU - B * (K * u ^ 2)| ≤ E * u ^ 2) :
    rL < -(B * a) - K * v ^ 2 ∧ K * v ^ 2 < rU := by
  have huv : K * v ^ 2 ≤ K * u ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu 2) hK
  have hmargin' := mul_lt_mul_of_pos_right hmargin (sq_pos_of_pos hu)
  exact ⟨by linarith only [huv, hmargin', (abs_le.mp hL).2],
    by linarith only [huv, hmargin', (abs_le.mp hU).1]⟩

/-- The derivative of the mass coordinate, after controlling the stiffness
term in the derivative of the product (paper line 2305). -/
public theorem shooting_mass_derivative {b m : ℕ} [NeZero b] {ν r : ℝ → ℝ} {mass : ℝ}
    (hν : DifferentiableAt ℝ ν mass) (hr : DifferentiableAt ℝ r mass)
    (hlo : 3 / 4 ≤ ν mass) (hhi : ν mass ≤ 5 / 4)
    (hz : 0 ≤ zCoord b m ν r mass)
    (herror : |r mass * deriv ν mass| ≤ ((b : ℝ) ^ m) ^ 2 * zCoord b m ν r mass / 2) :
    1 / 4 * ((b : ℝ) ^ m) ^ 2 * zCoord b m ν r mass ≤ deriv r mass ∧
      deriv r mass ≤ 2 * ((b : ℝ) ^ m) ^ 2 * zCoord b m ν r mass := by
  let W := ((b : ℝ) ^ m) ^ 2 * zCoord b m ν r mass
  have hb : (b : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne b))
  have hW : W = deriv (fun l => ν l * r l) mass := by
    dsimp only [W, zCoord]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hw : 0 ≤ W := mul_nonneg (sq_nonneg _) hz
  have he : |r mass * deriv ν mass| ≤ W / 2 := herror
  change W = deriv (ν * r) mass at hW
  rw [deriv_mul hν hr] at hW
  have hx : W / 2 ≤ ν mass * deriv r mass := by
    nlinarith only [hW, (abs_le.mp he).2]
  have hy : ν mass * deriv r mass ≤ 3 * W / 2 := by
    nlinarith only [hW, (abs_le.mp he).1]
  have hd : 0 ≤ deriv r mass := nonneg_of_mul_nonneg_right
    ((div_nonneg hw (by norm_num)).trans hx) (by linarith only [hlo])
  have hl := mul_le_mul_of_nonneg_right hlo hd
  have hh := mul_le_mul_of_nonneg_right hhi hd
  constructor
  · rw [mul_assoc]
    change 1 / 4 * W ≤ _
    linarith only [hx, hh, hw]
  · rw [mul_assoc]
    change _ ≤ 2 * W
    linarith only [hy, hl]

end Phi44.Proofs
