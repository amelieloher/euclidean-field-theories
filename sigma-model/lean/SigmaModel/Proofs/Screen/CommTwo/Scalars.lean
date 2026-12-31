module

public import SigmaModel.Proofs.Screen.SeparatedDual.LogTelescope
public import SigmaModel.Statements.Screen.Decrease
import Mathlib.Tactic.FieldSimp

/-! Scalar summation and absorption estimates in L6038–L6042. -/

public section

namespace SigmaModel.ScreenCommTwo

open MeasureTheory
open scoped ENNReal

theorem ratio_weight {L J j : ℕ} (hL : 2 ≤ L) (hj : j ≤ J) :
    ((L ^ j : ℕ) / (L ^ J : ℕ) : ℝ) = ((L : ℝ) ^ (J - j))⁻¹ := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he : (L : ℝ) ^ J = (L : ℝ) ^ j * (L : ℝ) ^ (J - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  push_cast
  rw [he]
  field_simp

theorem weights_sum {L J : ℕ} (hL : 2 ≤ L) :
    (∑ j ∈ Finset.range (J + 1), ((L : ℝ) ^ (J - j))⁻¹) ≤ 2 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hrefl := Finset.sum_range_reflect (fun j => ((L : ℝ) ^ j)⁻¹) (J + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [hrefl]
  simp_rw [← inv_pow]
  have h : (∑ j ∈ Finset.range (J + 1), ((L : ℝ)⁻¹) ^ j) ≤
      ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j := by
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (by positivity) (by
      simpa using (inv_le_inv₀ (by positivity : (0 : ℝ) < L) (by norm_num : (0 : ℝ) < 2)).2 hL') _
  refine h.trans ?_
  have hs := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hsum := hs.sum_le_tsum (Finset.range (J + 1)) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum
  norm_num at hsum
  exact hsum

theorem weighted_logs (L : ℕ) (hL : 2 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      (∑ j ∈ Finset.range (J + 1), ((L : ℝ) ^ (J - j))⁻¹ *
        screenLog (L ^ J : ℕ) (L ^ j : ℕ) ^ 2) ≤ C := by
  obtain ⟨C, hC, h⟩ := ScreenLogTelescope.proof L hL
  refine ⟨C, hC, fun J => ?_⟩
  have h' := h J J
  simp only [min_self, ← Nat.cast_pow] at h'
  have hlog : screenLog (L ^ J : ℕ) (L ^ J : ℕ) = 1 := by
    simp [screenLog]
  rw [hlog, one_pow, mul_one] at h'
  rw [← Finset.sum_range_reflect
    (fun j => ((L : ℝ) ^ (J - j))⁻¹ * screenLog (L ^ J : ℕ) (L ^ j : ℕ) ^ 2)]
  apply (le_trans ?_ h')
  apply Finset.sum_le_sum
  intro i hi
  have he : J - (J - i) = i := by
    have := Finset.mem_range.mp hi
    omega
  simp [he]

theorem radius_bounds {L J : ℕ} (hL : 2 ≤ L) {v : ℝ}
    (hv : Real.exp 1 * screenProfileInner (L ^ J : ℕ) (1 / 100) ≤ v) :
    (1 : ℝ) ≤ (L ^ J : ℕ) ∧
      2 * (L ^ J : ℕ) ≤ screenProfileInner (L ^ J : ℕ) (1 / 100) ∧
      ((L ^ J : ℕ) : ℝ) ≤ v := by
  have hr : (1 : ℝ) ≤ (L ^ J : ℕ) := by
    exact_mod_cast Nat.one_le_pow J L (by omega : 0 < L)
  have hu : 2 * (L ^ J : ℕ) ≤ screenProfileInner (L ^ J : ℕ) (1 / 100) := by
    unfold screenProfileInner
    field_simp
    linarith
  have h := le_mul_of_one_le_left (show 0 ≤ screenProfileInner (L ^ J : ℕ) (1 / 100) by
    linarith) (show 1 ≤ Real.exp 1 by simp)
  exact ⟨hr, hu, by linarith⟩

theorem beta_le_radius {n L J : ℕ} {K β : ℝ} {B : ℕ → ℝ} (hL : 2 ≤ L) (hK : 0 < K)
    (hdata : IsScreenScaleData n L J K β B) : β ≤ K * (L ^ J : ℕ) := by
  have hr : (1 : ℝ) ≤ (L ^ J : ℕ) := by
    exact_mod_cast Nat.one_le_pow J L (by omega : 0 < L)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((L ^ J : ℕ) : ℝ) by linarith)
  refine hdata.2.1.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  unfold screenLog
  rw [div_one, max_eq_right (Real.log_nonneg hr)]
  linarith

theorem traceBound_one {n L J t w : ℕ} (β : ℝ) (B : ℕ → ℝ)
    (X : Finset (Site t w)) (μ : Measure (Config (Site t w) n))
    (hM : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    1 ≤ (screenTraceBound L (L ^ J) J β B X μ).toReal := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono hM.ne (by
    unfold screenTraceBound
    exact le_sup_left)

end SigmaModel.ScreenCommTwo
