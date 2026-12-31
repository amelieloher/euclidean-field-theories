module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The symmetric dyadic cuts of Lemma 10.2. -/

namespace KPZ.Boxes

/-- Stop at the last cut whose distance from the endpoint is at least four. -/
public theorem exists_depth {t : ℝ} (ht : 16 ≤ t) :
    ∃ J : ℕ, 1 ≤ J ∧ 4 * (2 : ℝ) ^ (J + 1) ≤ t ∧ t < 8 * (2 : ℝ) ^ (J + 1) := by
  have hex : ∃ j : ℕ, t < 8 * (2 : ℝ) ^ (j + 1) := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, hj.trans_le ?_⟩
    rw [pow_succ]
    linarith only [show 0 ≤ (2 : ℝ) ^ j by positivity]
  let J := Nat.find hex
  have hJ := Nat.find_spec hex
  have hJ₀ : J ≠ 0 := by
    intro he
    have hh : t < 8 * (2 : ℝ) ^ (J + 1) := hJ
    rw [he] at hh
    norm_num at hh
    linarith
  refine ⟨J, Nat.one_le_iff_ne_zero.mpr hJ₀, ?_, hJ⟩
  have hh : ¬ t < 8 * (2 : ℝ) ^ (J - 1 + 1) := Nat.find_min hex (by omega : J - 1 < J)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hJ₀)] at hh
  rw [pow_succ]
  linarith only [not_lt.mp hh]

/-- Cut times, from the left endpoint through the two reflected sequences. -/
@[expose] public noncomputable def cutTime (t : ℝ) (J : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else if i ≤ J then t / (2 : ℝ) ^ (J + 2 - i)
  else if i ≤ 2 * J then t - t / (2 : ℝ) ^ (i - J + 1)
  else t

/-- Level of a piece, with the central piece numbered zero. -/
@[expose] public def pieceLevel (J j : ℕ) : ℕ := (J - j) + (j - J)

public theorem cutTime_zero (t : ℝ) (J : ℕ) : cutTime t J 0 = 0 := by simp [cutTime]

public theorem cutTime_last (t : ℝ) (J : ℕ) (hJ : 1 ≤ J) :
    cutTime t J (2 * J + 1) = t := by
  unfold cutTime
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem cutTime_reflect (t : ℝ) (J i : ℕ) (hJ : 1 ≤ J) (hi : i ≤ 2 * J + 1) :
    cutTime t J (2 * J + 1 - i) = t - cutTime t J i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · rw [Nat.sub_zero, cutTime_last t J hJ, cutTime_zero, sub_zero]
  by_cases hlast : i = 2 * J + 1
  · rw [hlast, Nat.sub_self, cutTime_zero, cutTime_last t J hJ, sub_self]
  by_cases hleft : i ≤ J
  · rw [cutTime, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    conv_rhs => rw [cutTime, ite_eq_right hi₀.ne', ite_eq_left hleft]
    rw [show 2 * J + 1 - i - J + 1 = J + 2 - i by omega]
  · rw [cutTime, ite_eq_right (by omega), ite_eq_left (by omega)]
    conv_rhs => rw [cutTime, ite_eq_right hi₀.ne', ite_eq_right hleft, ite_eq_left (by omega)]
    rw [show J + 2 - (2 * J + 1 - i) = i - J + 1 by omega, sub_sub_cancel]

/-- Each duration is comparable to the dyadic duration at its level. -/
public theorem duration_bounds {t : ℝ} (ht : 0 ≤ t) {J j : ℕ} (hJ : 1 ≤ J) (hj : j ≤ 2 * J) :
    let d := cutTime t J (j+1) - cutTime t J j
    let m := pieceLevel J j
    t / (2 : ℝ) ^ (m+2) ≤ d ∧ d ≤ t / (2 : ℝ) ^ m := by
  have left (i : ℕ) (hi : i < J) :
      t / (2 : ℝ) ^ (J-i+2) ≤ cutTime t J (i+1) - cutTime t J i ∧
        cutTime t J (i+1) - cutTime t J i ≤ t / (2 : ℝ) ^ (J-i) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [cutTime_zero, sub_zero]
      have h := show cutTime t J (0+1) = t / (2 : ℝ) ^ (J+1) by
        unfold cutTime
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show J+2-(0+1) = J+1 by omega]
      rw [h, Nat.sub_zero, pow_succ _ (J+1), pow_succ _ J]
      constructor <;> apply div_le_div_of_nonneg_left ht (by positivity) <;>
        nlinarith only [show 0 ≤ (2 : ℝ)^J by positivity]
    · have h₁ : cutTime t J (i+1) = t / (2 : ℝ) ^ (J-i+1) := by
        unfold cutTime
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show J+2-(i+1) = J-i+1 by omega]
      have h₂ : cutTime t J i = t / (2 : ℝ) ^ (J-i+2) := by
        unfold cutTime
        rw [ite_eq_right hi₀.ne', ite_eq_left hi.le, show J+2-i = J-i+2 by omega]
      rw [h₁, h₂]
      have he : t / (2 : ℝ) ^ (J-i+1) - t / (2 : ℝ) ^ (J-i+2) =
          t / (2 : ℝ) ^ (J-i+2) := by
        simp only [show J-i+2 = (J-i+1)+1 by omega, pow_succ]
        field_simp
        ring
      rw [he, pow_succ _ (J-i+1), pow_succ _ (J-i)]
      refine ⟨le_rfl, div_le_div_of_nonneg_left ht (by positivity) ?_⟩
      nlinarith only [show 0 ≤ (2 : ℝ)^(J-i) by positivity]
  dsimp only [pieceLevel]
  rcases lt_trichotomy j J with h | heq | h
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.add_zero]
    exact left j h
  · subst j
    rw [Nat.sub_self, Nat.zero_add]
    have h₁ : cutTime t J J = t / 4 := by
      unfold cutTime
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, show J+2-J = 2 by omega]
      norm_num
    have h₂ : cutTime t J (J+1) = t - t / 4 := by
      rw [show J+1 = 2*J+1-J by omega, cutTime_reflect t J J hJ (by omega), h₁]
    rw [h₁, h₂]
    norm_num
    constructor <;> linarith only [ht]
  · let i := 2 * J - j
    have hi : i < J := by dsimp [i]; omega
    have he₁ : j+1 = 2*J+1-i := by dsimp [i]; omega
    have he₂ : j = 2*J+1-(i+1) := by dsimp [i]; omega
    have hd : cutTime t J (j+1) - cutTime t J j = cutTime t J (i+1) - cutTime t J i := by
      conv_lhs =>
        rw [he₁, cutTime_reflect t J i hJ (by omega)]
        rw [he₂, cutTime_reflect t J (i+1) hJ (by omega)]
      ring
    rw [show J-j+(j-J) = J-i by dsimp [i]; omega, hd]
    exact left i hi

/-- The levels consist of one central piece and two pieces at each other level. -/
public theorem sum_pieceLevel {J : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin (2*J+1), f (pieceLevel J j.val)) =
      f 0 + 2 * ∑ j ∈ Finset.range J, f (j+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (pieceLevel J j)), show 2*J+1 = J + (J+1) by omega, Finset.sum_range_add]
  have hL : (∑ j ∈ Finset.range J, f (pieceLevel J j)) =
      ∑ j ∈ Finset.range J, f (j+1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    congr 1
    unfold pieceLevel
    omega
  have hR : (∑ j ∈ Finset.range (J+1), f (pieceLevel J (J+j))) =
      f 0 + ∑ j ∈ Finset.range J, f (j+1) := by
    rw [Finset.sum_range_succ']
    simp [pieceLevel, add_comm]
  rw [hL, hR]
  ring

end KPZ.Boxes
