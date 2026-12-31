module

public import SigmaModel.Proofs.Tilt.RectangleMoments.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale thresholds for the rectangle errors in TiltRectangleMoments, P2:L5325–5329. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.TiltRectangleMoments

open Tilt

theorem twice_core_side_le {b : ℕ} (hb : 100 ≤ b) : b ≤ 2 * (b - 4 * collar b) := by
  have h := collar_eight_le hb
  omega

theorem tile_card_pos {h b : ℕ} (hb : 0 < b) (hh : b ≤ h) : 0 < Fintype.card (Tile h b) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_pos (Nat.div_pos hh hb) (Nat.div_pos hh hb)

theorem square_le_four_tile_area {h b : ℕ} (hb : 0 < b) (hh : b ≤ h) :
    (h : ℝ) ^ 2 ≤ 4 * (Fintype.card (Tile h b) : ℝ) * (b : ℝ) ^ 2 := by
  have hq := Nat.div_pos hh hb
  have he := Nat.mod_add_div h b
  have hr := Nat.mod_lt h hb
  have ht : h ≤ 2 * (h / b) * b := by
    have hm := Nat.mul_le_mul_right b hq
    rw [Nat.mul_assoc]
    rw [mul_comm b (h / b)] at he
    simp only [Nat.succ_eq_add_one, zero_add, one_mul] at hm
    omega
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  have ht' : (h : ℝ) ≤ 2 * (↑(h / b) : ℝ) * b := by exact_mod_cast ht
  calc
    _ ≤ (2 * (↑(h / b) : ℝ) * b)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht' _
    _ = _ := by ring

theorem square_le_sixteen_core_area {h b : ℕ} (hb : 100 ≤ b) (hh : b ≤ h) :
    (h : ℝ) ^ 2 ≤ 16 * (Fintype.card (Tile h b) : ℝ) * ((b - 4 * collar b : ℕ) : ℝ) ^ 2 := by
  refine (square_le_four_tile_area (show 0 < b by omega) hh).trans ?_
  have hside' : (b : ℝ) ≤ 2 * ((b - 4 * collar b : ℕ) : ℝ) := by
    exact_mod_cast twice_core_side_le hb
  calc
    _ ≤ 4 * (Fintype.card (Tile h b) : ℝ) * (2 * ((b - 4 * collar b : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hside' _)
        (by positivity)
    _ = _ := by ring

private theorem tendsto_sqrt_nat : Tendsto (fun b : ℕ => Real.sqrt b) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_sqrt_exp_small {a : ℝ} (ha : 0 < a) (C : ℝ) (p : ℕ) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, C * (Real.sqrt b) ^ p * Real.exp (-a * Real.sqrt b) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) a ha).comp tendsto_sqrt_nat
  have h' := h.const_mul C
  simp only [mul_zero, Function.comp_def, ← mul_assoc, Real.rpow_natCast] at h'
  exact h'.eventually_le_const he

theorem eventually_other_budget {a ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ b : ℕ in atTop, C * (b : ℝ)^2 * Real.exp (-a * collar b) ≤ ε := by
  filter_upwards [eventually_sqrt_exp_small ha C 4 he] with b hb
  have heq : (Real.sqrt b) ^ 4 = (b : ℝ)^2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [heq] at hb
  refine le_trans ?_ hb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (sqrt_le_collar b) ha.le]

theorem eventually_exterior_budget {a ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ b : ℕ in atTop,
      C * (4 * b * collar b + (b : ℝ)^2 * Real.exp (-a * collar b)) ≤
        ε * ((b - 4 * collar b : ℕ) : ℝ)^2 := by
  have hsqrt := tendsto_sqrt_nat.eventually_ge_atTop (64 * (C + 1) / ε + 1)
  filter_upwards [hsqrt, eventually_ge_atTop 100,
    eventually_other_budget ha (show 0 < ε / 8 by positivity) hC] with b hbig hb hother
  have hb' : (100 : ℝ) ≤ b := by exact_mod_cast hb
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) b)
  have hs₁ : 1 ≤ Real.sqrt b := by nlinarith [Real.sqrt_nonneg (b : ℝ)]
  have hc : (collar b : ℝ) ≤ 2 * Real.sqrt b := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (b : ℝ))
    unfold collar
    linarith
  have he' : 64 * C ≤ ε * Real.sqrt b := by
    have hlo := (div_le_iff₀ he).mp (show 64 * (C + 1) / ε ≤ Real.sqrt b by linarith)
    nlinarith
  have hside : (b : ℝ) ≤ 2 * ((b - 4 * collar b : ℕ) : ℝ) := by
    exact_mod_cast twice_core_side_le hb
  have hcore : (b : ℝ)^2 / 4 ≤ ((b - 4 * collar b : ℕ) : ℝ)^2 := by
    nlinarith [sq_nonneg ((b - 4 * collar b : ℕ) : ℝ),
      mul_nonneg (sub_nonneg.mpr hside) (add_nonneg (Nat.cast_nonneg (α := ℝ) b)
        (show 0 ≤ 2 * ((b - 4 * collar b : ℕ) : ℝ) by positivity))]
  have hstrip : C * (4 * b * collar b) ≤ (ε / 8) * (b : ℝ)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ C * (4 * (b : ℝ)) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right he'
      (show 0 ≤ Real.sqrt b * (b : ℝ) / 8 by positivity)
    calc
      _ = C * (4 * (b : ℝ)) * collar b := by ring
      _ ≤ C * (4 * (b : ℝ)) * (2 * Real.sqrt b) := h₁
      _ = (64 * C) * (Real.sqrt b * b / 8) := by ring
      _ ≤ (ε * Real.sqrt b) * (Real.sqrt b * b / 8) := h₂
      _ = _ := by linear_combination (ε * b / 8) * hs
  have hother' : C * (b ^ 2 * Real.exp (-a * collar b)) ≤ (ε / 8) * (b : ℝ)^2 := by
    have hb1 : 1 ≤ (b : ℝ)^2 := by nlinarith
    rw [← mul_assoc]
    exact hother.trans (le_mul_of_one_le_right (by positivity) hb1)
  rw [mul_add]
  nlinarith [mul_le_mul_of_nonneg_left hcore he.le]

theorem rectangle_side_threshold {a c e η γ K P : ℝ} (ha : 0 < a) (hc : 0 < c)
    (he : 0 < e) (hη : 0 < η) (hγ : 0 < γ) (hK : 0 ≤ K) (N : ℕ) :
    ∃ b₀ : ℕ, 100 ≤ b₀ ∧ ∀ b ≥ b₀, 100 ≤ b ∧ N ≤ b - 4 * collar b ∧
      K * (4 * b * collar b + (b : ℝ)^2 * Real.exp (-a * collar b)) ≤
        η * ((b - 4 * collar b : ℕ) : ℝ)^2 ∧
      K * (b : ℝ)^2 * Real.exp (-a * collar b) ≤ γ ∧ P * Real.exp (-c * Real.sqrt b) ≤ e := by
  have hbEV := (eventually_exterior_budget ha hη hK).and (eventually_other_budget ha hγ hK)
  have hbLoc := eventually_sqrt_exp_small hc P 0 he
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (hbEV.and hbLoc)
  refine ⟨max (max b₀ 100) (2*N), by omega, fun b hb => ?_⟩
  have hb100 : 100 ≤ b := by omega
  have hside := twice_core_side_le hb100
  obtain ⟨⟨hbE, hbγ⟩, hbL⟩ := hb₀ b (by omega)
  exact ⟨hb100, by omega, hbE, hbγ, by simpa only [pow_zero, mul_one] using hbL⟩

end SigmaModel.TiltRectangleMoments
