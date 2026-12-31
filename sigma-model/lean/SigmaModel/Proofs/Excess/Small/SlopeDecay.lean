module

public import SigmaModel.Statements.Excess.Continuation
public import SigmaModel.Proofs.Reflection.Slit.Slit

/-! `CountSlopeDecay.Stmt`, L7150–L7155 and L7199–L7213.
-/

public section

namespace SigmaModel

theorem CountSlopeDecay.proof : CountSlopeDecay.Stmt := by
  obtain ⟨ρ₀, hρ₀, hρ₀1, hslit⟩ := CountSlitContraction.proof
  intro s₀ C k₀ hs hC hk₀
  let ρ : ℝ := max ρ₀ (1 / 2)
  have hρ : 0 < ρ := lt_max_of_lt_left hρ₀
  have hρ1 : ρ < 1 := max_lt hρ₀1 (by norm_num)
  have hl : 0 < Real.log 200 := Real.log_pos (by norm_num)
  let δ : ℝ := -Real.log ρ / Real.log 200
  have hδ : 0 < δ := div_pos (neg_pos.2 (Real.log_neg hρ hρ1)) hl
  have hδ1 : δ < 1 := by
    rw [div_lt_one hl, ← Real.log_inv]
    refine Real.log_lt_log (inv_pos.2 hρ) ?_
    calc ρ⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_max_right _ _)
      _ < 200 := by norm_num
  have hρδ : ρ * (200 : ℝ) ^ δ = 1 := by
    rw [Real.rpow_def_of_pos (by norm_num), show Real.log 200 * δ = -Real.log ρ by
      dsimp [δ]; field_simp, Real.exp_neg, Real.exp_log hρ, mul_inv_cancel₀ hρ.ne']
  have hk : (0 : ℝ) < k₀ := by linarith
  let C' : ℝ := C * (25 * k₀) * (25 * k₀) ^ δ
  have hC' : 0 < C' := by positivity
  refine ⟨C', δ, hC', hδ, hδ1, ?_⟩
  intro G hS hdata X₀ hX₀
  obtain ⟨-, -, hanti, -, hpt⟩ := hS
  have main : ∀ j : ℕ, ∀ X : ℝ, s₀ < X → X < 200 ^ j * (25 * k₀) →
      countSlope s₀ G X ≤ C' * X ^ (-δ) := by
    have base (X : ℝ) (hX : s₀ < X) (hX' : X < 25 * k₀) : countSlope s₀ G X ≤ C' * X ^ (-δ) := by
      have hXp : 0 < X := hs.trans hX
      refine (hpt X hX).2.1.trans ?_
      have h1 : 1 ≤ (25 * (k₀ : ℝ)) ^ δ * X ^ (-δ) := by
        rw [Real.rpow_neg hXp.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hXp.le]
        exact Real.one_le_rpow ((one_le_div hXp).2 hX'.le) hδ.le
      calc C * X ≤ C * (25 * k₀) := mul_le_mul_of_nonneg_left hX'.le hC.le
        _ ≤ C * (25 * k₀) * ((25 * (k₀ : ℝ)) ^ δ * X ^ (-δ)) :=
          le_mul_of_one_le_right (by positivity) h1
        _ = _ := by simp only [C']; ring
    intro j
    induction j with
    | zero => intro X hX hX'; exact base X hX (by simpa using hX')
    | succ j ih =>
      intro X hX hX'
      rcases lt_or_ge X (25 * k₀) with hc | hc
      · exact base X hX hc
      have hXp : 0 < X := hs.trans hX
      let k := ⌊X / 25⌋₊
      have hkl : (k : ℝ) ≤ X / 25 := Nat.floor_le (by positivity)
      have hku : X / 25 < k + 1 := Nat.lt_floor_add_one _
      have hkk : k₀ ≤ k := Nat.le_floor (by linarith)
      have hkkR : (k₀ : ℝ) ≤ k := by exact_mod_cast hkk
      have hk1 : (1 : ℝ) ≤ k := by
        have : 0 < k₀ := by exact_mod_cast hk
        exact_mod_cast (show 1 ≤ k by omega)
      have h1 := hanti (show s₀ < 25 * (k : ℝ) by linarith) hX (by linarith)
      have h2 := hslit _ _ _ (hanti (show s₀ < (k : ℝ) / 4 by linarith)
        (show s₀ < 7 * (k : ℝ) by linarith) (by linarith)) (hdata k hkk)
      have h3 := hanti (show s₀ < X / 200 by linarith) (show s₀ < (k : ℝ) / 4 by linarith)
        (by linarith)
      have h4 := ih (X / 200) (by linarith) (by rw [pow_succ] at hX'; linarith)
      have h5 : 0 ≤ countSlope s₀ G ((k : ℝ) / 4) := (hpt _ (by linarith)).1
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ ρ * countSlope s₀ G ((k : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h5
        _ ≤ ρ * (C' * (X / 200) ^ (-δ)) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hρ.le
        _ = (ρ * 200 ^ δ) * (C' * X ^ (-δ)) := by
          rw [Real.div_rpow hXp.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 200),
            div_inv_eq_mul]
          ring
        _ = _ := by rw [hρδ, one_mul]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (X₀ / (25 * k₀)) (show (1 : ℝ) < 200 by norm_num)
  exact main j X₀ (by linarith) ((div_lt_iff₀ (by positivity)).1 hj)

end SigmaModel
