module

public import SigmaModel.Proofs.Del.RefinementEstimates.TowerGeometry

/-!
# DelRefinementEstimates: choosing the two buffers and the side threshold
All choices here are made after the fine depth is fixed, as in P2:L4419–4422.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del Stiff

/-- An exponential tail can be bounded by the residual scale at every tracked depth. -/
theorem residual_screen {L k : ℕ} (hL : 1 ≤ L) {rate A : ℝ} (ha : 0 < rate) (hA : 0 ≤ A) :
    ∃ b : ℕ, ∀ j ≤ k,
      2*A*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*b) ≤
        meshSpacing L j^(9/5 : ℝ) := by
  have hL₀ : 0 < L := by omega
  let P := 2*A*CompactMargins.expMass (rate/2)
  have hmass : 0 ≤ CompactMargins.expMass (rate/2) :=
    (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)).trans
      (CompactMargins.site_exp_sum (half_pos ha) (0 : Site 1 1))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let q := (L : ℝ)^(-(9/5 : ℝ))
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by norm_num)
  obtain ⟨b, hb⟩ := exists_small_exponential (half_pos ha)
    (show 0 < q^k/(1+P) by positivity)
  refine ⟨b, fun j hj => ?_⟩
  rw [meshSpacing_rpow hL₀]
  change P*Real.exp (-(rate/2)*b) ≤ q^j
  calc
    _ ≤ P*(q^k/(1+P)) := mul_le_mul_of_nonneg_left hb hP
    _ ≤ q^k := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 1+P)).2
      nlinarith only [pow_nonneg hq.le k]
    _ ≤ _ := pow_le_pow_of_le_one hq.le hq₁ hj

/-- A uniform side threshold ensures room both for reflection and for physical lifts. -/
theorem buffered_sides {L k s m : ℕ} (hL : 1 ≤ L) {rad a : ℝ} (hrad : 0 ≤ rad) (ha : 0 < a) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (S : Schedule), S.n = 3 → S.Valid → H₀ ≤ S.H →
      a*rBeta 3 S.β ≤ S.R →
      ∀ l ≤ S.J, (4*(L^k*(s+k*(2*m+2)))+1 ≤ S.sideAt false l) ∧
        ∀ j ≤ k, 1000*(rad+10)/meshSpacing L j < S.sideAt false l := by
  let nb := 4*(L^k*(s+k*(2*m+2)))+1
  let B := (nb : ℝ)+1000*(rad+10)*(L : ℝ)^k
  obtain ⟨H₀, hH₀, H⟩ := eventually_large_sides 3 le_rfl ha B
  refine ⟨H₀, hH₀, fun S hn hS hH hR l hl => ?_⟩
  have hb := H S hn hS hH hR l hl
  have hB : (nb : ℝ) ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨Nat.cast_le.mp (hB.trans hb.le), fun j hj => ?_⟩
  rw [div_eq_mul_inv, meshSpacing_inv]
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have he : 1000*(rad+10)*(L : ℝ)^j ≤ 1000*(rad+10)*(L : ℝ)^k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL' hj) (by positivity)
  exact (he.trans (by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) nb])).trans_lt hb

end SigmaModel.DelRefinementEstimates
