module

public import SigmaModel.Proofs.Loc.Score.Scales

/-! The log-power budget for the one-site chord score error, L3065–L3076. -/

public section

namespace SigmaModel.LocScore

theorem siteError_budget {s b M N U C Δ upper d δ near : ℝ}
    (hs : 1 ≤ s) (hb : 0 < b) (hM : 0 ≤ M) (hN : 0 ≤ N) (hU : 0 ≤ U)
    (hC : 0 ≤ C) (hΔ : 0 ≤ Δ) (hupper : 0 ≤ upper) (hd : 0 ≤ d) (hdN : d ≤ N)
    (hnear : near ≤ b⁻¹) (hδ : (2 * s ^ 14 + 1) ^ 2 * δ ≤ b⁻¹) :
    let B := M * s ^ 30
    let D := 4 * B
    let ε := 2 * B / Real.sqrt b
    let Kkin := 2 * M * (M ^ 2 + 2) * upper * N
    let Kpoly := 120 * 9 * C * (4 * M) ^ 5 * U
    let Ktransition := (300 * (2 * M) ^ 3 + 4 * Δ * M) * N
    let Kjac := 4 * M * N
    M * near +
      (2 * B * (B ^ 2 + 2) * upper * d * b⁻¹ +
        120 * (2 * s ^ 14 + 1) ^ 2 * C * D ^ 5 * U * b⁻¹ +
        (2 * s ^ 14 + 1) ^ 2 * δ) +
      (300 * Real.sqrt b * ε ^ 3 + 2 * Δ * (Real.sqrt b)⁻¹ * ε) * d +
      4 * B * d * b⁻¹ ≤
        (Kkin + Kpoly + Ktransition + Kjac + M + 1) * b⁻¹ * s ^ 178 := by
  intro B D ε Kkin Kpoly Ktransition Kjac
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hp (m : ℕ) (hm : m ≤ 178) : s ^ m ≤ s ^ 178 := pow_le_pow_right₀ hs hm
  have hs178 : 1 ≤ s ^ (178 : ℕ) := one_le_pow₀ hs
  have hNear : M * near ≤ M * b⁻¹ * s ^ 178 :=
    (mul_le_mul_of_nonneg_left hnear hM).trans (le_mul_of_one_le_right (by positivity) hs178)
  have hKin : 2 * B * (B ^ 2 + 2) * upper * d * b⁻¹ ≤ Kkin * b⁻¹ * s ^ 178 := by
    have hh : B ^ 2 + 2 ≤ (M ^ 2 + 2) * s ^ 60 := by
      dsimp [B]
      rw [mul_pow, ← pow_mul, add_mul]
      norm_num
      linarith only [one_le_pow₀ hs (n := 60)]
    calc
      _ ≤ 2 * B * ((M ^ 2 + 2) * s ^ 60) * upper * N * b⁻¹ := by gcongr
      _ = Kkin * b⁻¹ * s ^ 90 := by dsimp [Kkin, B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp 90 (by norm_num)) (by dsimp [Kkin]; positivity)
  have hPoly : 120 * (2 * s ^ 14 + 1) ^ 2 * C * D ^ 5 * U * b⁻¹ ≤
      Kpoly * b⁻¹ * s ^ 178 := by
    have hpow : 1 ≤ s ^ 14 := one_le_pow₀ hs
    have hR : (2 * s ^ 14 + 1) ^ 2 ≤ 9 * s ^ 28 := by
      calc
        _ ≤ (3 * s ^ 14) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    calc
      _ ≤ 120 * (9 * s ^ 28) * C * D ^ 5 * U * b⁻¹ := by gcongr
      _ = _ := by dsimp [Kpoly, D, B]; ring
  have hSmooth : (2 * s ^ 14 + 1) ^ 2 * δ ≤ 1 * b⁻¹ * s ^ 178 := by
    rw [one_mul]
    exact hδ.trans (le_mul_of_one_le_right (by positivity) hs178)
  have hTrans : (300 * Real.sqrt b * ε ^ 3 + 2 * Δ * (Real.sqrt b)⁻¹ * ε) * d ≤
      Ktransition * b⁻¹ * s ^ 178 := by
    have hsqrt := Real.sqrt_pos.2 hb
    have he₁ : Real.sqrt b * ε ^ 3 = (2 * B) ^ 3 * b⁻¹ := by
      dsimp [ε]
      have he : Real.sqrt b ^ 3 = b * Real.sqrt b := by
        rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, Real.sq_sqrt hb.le]
      rw [div_pow, he]
      field_simp [hb.ne', hsqrt.ne']
    have he₂ : (Real.sqrt b)⁻¹ * ε = (2 * B) * b⁻¹ := by
      dsimp [ε]
      rw [div_eq_mul_inv, mul_comm ((Real.sqrt b)⁻¹), mul_assoc, ← sq, inv_pow,
        Real.sq_sqrt hb.le]
    rw [mul_assoc 300, he₁, mul_assoc (2 * Δ), he₂]
    calc
      _ ≤ (300 * ((2 * B) ^ 3 * b⁻¹) + 2 * Δ * (2 * B * b⁻¹)) * N := by gcongr
      _ = (300 * (2 * M) ^ 3 * s ^ 90 + 4 * Δ * M * s ^ 30) * N * b⁻¹ := by dsimp [B]; ring
      _ ≤ (300 * (2 * M) ^ 3 * s ^ 178 + 4 * Δ * M * s ^ 178) * N * b⁻¹ := by
        gcongr <;> norm_num
      _ = _ := by dsimp [Ktransition]; ring
  have hJac : 4 * B * d * b⁻¹ ≤ Kjac * b⁻¹ * s ^ 178 := by
    calc
      _ ≤ 4 * B * N * b⁻¹ := by gcongr
      _ = Kjac * b⁻¹ * s ^ 30 := by dsimp [Kjac, B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp 30 (by norm_num)) (by dsimp [Kjac]; positivity)
  refine (add_le_add (add_le_add (add_le_add hNear
    (add_le_add (add_le_add hKin hPoly) hSmooth)) hTrans) hJac).trans_eq ?_
  ring

end SigmaModel.LocScore
