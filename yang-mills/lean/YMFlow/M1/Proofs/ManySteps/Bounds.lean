module

public import YMFlow.M1.Proofs.ManySteps.Qpoly
public import YMFlow.M1.Defs.Cstar
import YMFlow.Lib.Misc.Misc11

/-!
# The bounds on `Q`: Statement 4.17 (`ScalingConst`) applied to the forms `R^k`
-/

@[expose] public section

noncomputable section

open YMFlow
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

theorem onorm_mono {l : ℕ} {ν₁ ν₂ : ℝ} (h : ν₁ ≤ ν₂) (F : Form N l) :
    F.onorm ν₁ ≤ F.onorm ν₂ := by
  unfold Form.onorm
  refine ENNReal.tsum_le_tsum fun es => ?_
  gcongr

theorem onorm_smul {l : ℕ} (ν c : ℝ) (F : Form N l) :
    (c • F).onorm ν = ENNReal.ofReal |c| * F.onorm ν := by
  unfold Form.onorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun es => ?_
  have h0 : ENNReal.ofReal |c| = (‖c‖₊ : ℝ≥0∞) := by
    rw [← Real.norm_eq_abs, ofReal_norm]; rfl
  have h1 : ((‖(c • F) es‖₊ : ℝ≥0∞)) = ENNReal.ofReal |c| * ‖F es‖₊ := by
    show (‖c • F es‖₊ : ℝ≥0∞) = _
    rw [nnnorm_smul, ENNReal.coe_mul, h0]
  rw [h1, mul_left_comm]

theorem pullK_smul (K : Kern) {l : ℕ} (c : ℝ) (F : Form N l) :
    pullK K (c • F) = c • pullK K F := by
  funext fs
  unfold pullK
  simp only [Pi.smul_apply, smul_comm _ c]
  exact tsum_const_smul'' c

/-- Statement 4.17 for all degrees `1 ≤ l ≤ d` with common constants. -/
theorem scaling_uniform {p : BlockParams}
    (hS : ∀ l, 1 ≤ l → ∀ ν : ℝ, 0 < ν → ∃ c : ℝ, 0 < c ∧ ScalingConst N p l ν c)
    {ν : ℝ} (hν : 0 < ν) (d : ℕ) :
    ∃ c ν' C : ℝ, 0 < c ∧ 0 < ν' ∧ 0 ≤ C ∧ ∀ (l : ℕ), 1 ≤ l → l ≤ d → ∀ (m j : ℕ) (F : Form N l),
      F.VanishesOnGrad → F.onorm ν ≤ 1 →
        (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j))) := by
  induction d with
  | zero => exact ⟨1, 1, 0, one_pos, one_pos, le_refl _, fun l h1 h2 => absurd h2 (by omega)⟩
  | succ d ih =>
    obtain ⟨c, ν', C, hc, hν', hC, h⟩ := ih
    obtain ⟨c2, hc2, ν2, C2, hν2, h2⟩ := hS (d + 1) (by omega) ν hν
    refine ⟨min c c2, min ν' ν2, |C| + |C2|, lt_min hc hc2, lt_min hν' hν2, by positivity,
      fun l hl1 hld m j F hv hF => ?_⟩
    have hexp : ∀ (c₀ C₀ : ℝ), min c c2 ≤ c₀ → C₀ ≤ |C| + |C2| → 0 ≤ C₀ →
        ENNReal.ofReal (C₀ * Real.exp (-(c₀ * j))) ≤
          ENNReal.ofReal ((|C| + |C2|) * Real.exp (-(min c c2 * j))) := by
      intro c₀ C₀ hc₀ hC₀ hC₀0
      refine ENNReal.ofReal_le_ofReal ?_
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have : Real.exp (-(c₀ * j)) ≤ Real.exp (-(min c c2 * j)) := by
        rw [Real.exp_le_exp]; nlinarith
      calc C₀ * Real.exp (-(c₀ * j)) ≤ C₀ * Real.exp (-(min c c2 * j)) := by gcongr
        _ ≤ _ := by gcongr
    rcases Nat.lt_or_ge l (d + 1) with hlt | hge
    · refine (onorm_mono (min_le_left _ _) _).trans ((h l hl1 (by omega) m j F hv hF).trans ?_)
      by_cases hC0 : 0 ≤ C
      · exact hexp c C (min_le_left _ _) (by rw [abs_of_nonneg hC0]; linarith [abs_nonneg C2]) hC0
      · rw [ENNReal.ofReal_of_nonpos (by
          have : 0 ≤ Real.exp (-(c * j)) := (Real.exp_pos _).le
          nlinarith)]
        exact zero_le
    · have hl : l = d + 1 := by omega
      subst hl
      refine (onorm_mono (min_le_right _ _) _).trans (((h2 m j F).2 hv hF).2.trans ?_)
      by_cases hC0 : 0 ≤ C2
      · exact hexp c2 C2 (min_le_right _ _) (by rw [abs_of_nonneg hC0]; linarith [abs_nonneg C]) hC0
      · rw [ENNReal.ofReal_of_nonpos (by
          have : 0 ≤ Real.exp (-(c2 * j)) := (Real.exp_pos _).le
          nlinarith)]
        exact zero_le

/-- The weighted norm of the pull back of a form of weighted norm at most `A` which vanishes on
gradients. -/
theorem onorm_pullJ_le {p : BlockParams} {ν ν' c C A : ℝ} {l : ℕ} (hA : 0 < A) (F : Form N l)
    (hv : F.VanishesOnGrad) (hF : F.onorm ν ≤ ENNReal.ofReal A)
    (hS : ∀ (m j : ℕ) (F : Form N l), F.VanishesOnGrad → F.onorm ν ≤ 1 →
        (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j)))) (m j : ℕ) :
    (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (A * (C * Real.exp (-(c * j)))) := by
  set G : Form N l := A⁻¹ • F with hG
  have hGv : G.VanishesOnGrad := Lib.Misc.vanishes_smul _ hv
  have hGn : G.onorm ν ≤ 1 := by
    rw [hG, onorm_smul, abs_of_pos (inv_pos.2 hA)]
    calc ENNReal.ofReal A⁻¹ * F.onorm ν ≤ ENNReal.ofReal A⁻¹ * ENNReal.ofReal A := by gcongr
      _ = 1 := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 hA).le, inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]
  have hFG : F = A • G := by
    rw [hG, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have h1 : F.pullJ p m j = A • G.pullJ p m j := by
    rw [pullJ_eq, pullJ_eq, ← pullK_smul _ _, ← hFG]
  rw [h1, onorm_smul, abs_of_pos hA, ENNReal.ofReal_mul hA.le]
  gcongr
  exact hS m j G hGv hGn

end YMFlow.M1.ManySteps
