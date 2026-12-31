module

public import SigmaModel.Statements.Pin.Growth
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! PinMixedRecurrence, L4643–L4652. Backward contraction of the weighted G.
-/

public section

namespace SigmaModel

theorem PinMixedRecurrence.proof : PinMixedRecurrence.Stmt := by
  intro k b H G C ρ K hρ hρ1 hK hpos hH hGk hr hC
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  set T := 8 * K / (1 - ρ ^ 2) with hT
  have hT0 : 0 ≤ T := div_nonneg (by linarith) (by linarith)
  have hTe : (1 - ρ ^ 2) * T = 8 * K := by
    rw [hT]; field_simp [(by linarith : 1 - ρ ^ 2 ≠ 0)]
  -- b_i G_i ≤ T H_{i+1}
  have key : ∀ m, ∀ i, i + 1 + m = k → b i * G i ≤ T * H (i + 1) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have hik : i < k := by omega
      have hi1 : i + 1 = k := by omega
      obtain ⟨c0, c1, c2⟩ := hC i hik
      have hb := (hpos i hik.le).1
      have hG1 : G (i + 1) = 0 := by rw [hi1, hGk]
      rw [hG1, add_zero] at c1
      rw [hG1, mul_zero, zero_add] at c2
      have hH1 := (hpos (i + 1) (by omega)).2.1
      have c3 : b i * C i ≤ K * H (i + 1) := by
        have := mul_le_mul_of_nonneg_left c1 hb.le
        rwa [mul_div_cancel₀ _ hb.ne'] at this
      have c4 : 4 * K * H (i + 1) ≤ T * H (i + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hH1
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left c2 hb.le]
    | succ m ih =>
      intro i hi
      have hik : i < k := by omega
      obtain ⟨c0, c1, c2⟩ := hC i hik
      have hb := (hpos i hik.le).1
      have hb1 := (hpos (i + 1) (by omega)).1
      have hG1 := (hpos (i + 1) (by omega)).2.2
      have hH1 := (hpos (i + 1) (by omega)).2.1
      have h1 := ih (i + 1) (by omega)
      have h2 : H (i + 1 + 1) ≤ H (i + 1) := hH (i + 1) (by omega)
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hT0)
      have c3 : b i * C i ≤ K * (H (i + 1) + G (i + 1)) := by
        have := mul_le_mul_of_nonneg_left c1 hb.le
        rwa [mul_div_cancel₀ _ hb.ne'] at this
      have r1 := hr i hik
      have r2 : b i * ρ ^ 2 + 4 * K ≤ (1 + ρ ^ 2) / 2 * b (i + 1) := by
        have := mul_le_mul_of_nonneg_right r1 hb1.le
        have e : b i / b (i + 1) * (ρ ^ 2 + 4 * K / b i) * b (i + 1) =
            b i * ρ ^ 2 + 4 * K := by
          field_simp
        rwa [e] at this
      have r3 : (b i * ρ ^ 2 + 4 * K) * G (i + 1) ≤
          (1 + ρ ^ 2) / 2 * (b (i + 1) * G (i + 1)) := by
        have := mul_le_mul_of_nonneg_right r2 hG1
        linarith
      have r4 : (1 + ρ ^ 2) / 2 * (b (i + 1) * G (i + 1)) ≤
          (1 + ρ ^ 2) / 2 * (T * H (i + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have r5 : b i * G i ≤ b i * (ρ ^ 2 * G (i + 1) + 4 * C i) :=
        mul_le_mul_of_nonneg_left c2 hb.le
      have r6 : (1 + ρ ^ 2) / 2 * (T * H (i + 1)) + 4 * K * H (i + 1) = T * H (i + 1) := by
        have : 4 * K = (1 - ρ ^ 2) * T / 2 := by rw [hTe]; ring
        rw [this]; ring
      nlinarith
  intro i hik
  obtain ⟨c0, c1, c2⟩ := hC i hik
  have hb := (hpos i hik.le).1
  have hb1 := (hpos (i + 1) (by omega)).1
  have hH1 := (hpos (i + 1) (by omega)).2.1
  have g1 := key (k - (i + 1)) i (by omega)
  have g2 : b (i + 1) * G (i + 1) ≤ T * H (i + 1) := by
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · exact (key (k - (i + 2)) (i + 1) (by omega)).trans
        (mul_le_mul_of_nonneg_left (hH (i + 1) h) hT0)
    · have : i + 1 = k := by omega
      rw [this, hGk, mul_zero, ← this]; exact mul_nonneg hT0 hH1
  have g3 : G (i + 1) ≤ T * H (i + 1) / b (i + 1) := by
    rw [le_div_iff₀ hb1]; linarith
  have c3 : b i * C i ≤ K * (H (i + 1) + G (i + 1)) := by
    have := mul_le_mul_of_nonneg_left c1 hb.le
    rwa [mul_div_cancel₀ _ hb.ne'] at this
  have g4 := mul_le_mul_of_nonneg_left g3 hK
  calc b i * (G i + C i) = b i * G i + b i * C i := by ring
    _ ≤ T * H (i + 1) + (K * H (i + 1) + K * (T * H (i + 1) / b (i + 1))) := by linarith
    _ = _ := by ring

end SigmaModel
