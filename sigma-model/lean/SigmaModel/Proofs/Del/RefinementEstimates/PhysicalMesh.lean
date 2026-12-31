module

public import SigmaModel.Proofs.Del.RefinementEstimates.Scale
public import SigmaModel.Proofs.Del.RefinementEstimates.CellGeometry

/-!
# DelRefinementEstimates: physical scale and lattice windows
Conversion of powers and square buffers in P2:L4419–4428.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

/-- Mesh spacing at depth (j) below the starting lattice. -/
@[expose] noncomputable def meshSpacing (L j : ℕ) : ℝ := (L : ℝ)^(-(j : ℤ))

theorem meshSpacing_pos {L : ℕ} (hL : 0 < L) (j : ℕ) : 0 < meshSpacing L j := by
  unfold meshSpacing
  positivity

theorem meshSpacing_le_one {L : ℕ} (hL : 1 ≤ L) (j : ℕ) : meshSpacing L j ≤ 1 := by
  unfold meshSpacing
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))

theorem meshSpacing_inv (L j : ℕ) : (meshSpacing L j)⁻¹ = (L : ℝ)^j := by
  rw [meshSpacing, zpow_neg, inv_inv, zpow_natCast]

theorem meshSpacing_succ (L j : ℕ) :
    meshSpacing L (j+1) = meshSpacing L j/L := by
  simp only [meshSpacing, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, div_eq_mul_inv]
  ring

theorem meshSpacing_rpow {L : ℕ} (hL : 0 < L) (j : ℕ) (p : ℝ) :
    meshSpacing L j ^ p = ((L : ℝ)^(-p))^j := spacing_rpow hL j p

theorem meshSpacing_rpow_sq {L : ℕ} (hL : 0 < L) (j : ℕ) (p : ℝ) :
    meshSpacing L j ^ (2*p) = (((L : ℝ)^(-p))^2)^j := by
  rw [mul_comm, Real.rpow_mul (meshSpacing_pos hL j).le, meshSpacing_rpow hL,
    Real.rpow_two, pow_right_comm]

theorem ceil_mul_mesh_le {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) :
    (Nat.ceil (C/h) : ℝ)*h ≤ C+h := by
  have H := Nat.ceil_lt_add_one (div_nonneg hC hh.le)
  have hm := mul_lt_mul_of_pos_right H hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hm
  exact hm.le

theorem ceil_div_le {h C : ℝ} (hh : 0 < h) {s : ℕ} (hs : C ≤ (s : ℝ)*h) :
    Nat.ceil (C/h) ≤ s := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hs)

/-- A corner of the mesh triangle lies in the corresponding square about the origin. -/
theorem corner_mem_ball {R : ℕ} (o : Site R R) {h d : ℝ} (hh : 0 < h)
    (z : E2) (hz : z ∈ joinContDisk d) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    meshSite o (meshIndex h z+((a : ℤ),(b : ℤ))) ∈ ball o (Nat.ceil (d/h+1)+1) := by
  have h₀ := meshIndex_closedBall hh 0 z hz 0
  have h₁ := meshIndex_closedBall hh 0 z hz 1
  simp only [PiLp.zero_apply, zero_div, Int.floor_zero, sub_zero] at h₀ h₁
  have ha' : (a : ℤ) ≤ 1 := by exact_mod_cast ha
  have hb' : (b : ℤ) ≤ 1 := by exact_mod_cast hb
  have h := meshSite_mem_ball o (meshIndex h z+((a : ℤ),(b : ℤ))) (0,0)
    (r := Nat.ceil (d/h+1)+1) ?_ ?_
  · simpa only [meshSite, Int.cast_zero, show ((0,0) : Site R R) = 0 from rfl, add_zero] using h
  · simp only [meshIndex, Prod.fst_add, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at h₀ ⊢
    omega
  · simp only [meshIndex, Prod.snd_add, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at h₁ ⊢
    omega

end SigmaModel.DelRefinementEstimates
