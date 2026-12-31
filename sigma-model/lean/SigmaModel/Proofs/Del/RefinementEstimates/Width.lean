module

public import SigmaModel.Statements.Del.RefinementPieces

/-!
# DelRefinementEstimates: the physical width of the reverse changes
The logarithmic widening at P2:L4402–4412 is bounded after multiplication by the spacing.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Del

private theorem log_reverse_scale {L : ℕ} (hL : 2 ≤ L) {η τ t₀ : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (ht₀ : 0 < t₀) (j : ℕ) :
    -Real.log (reverseTolerance η j * reverseAccuracy L τ t₀ j) ≤
      -Real.log (η/32) - Real.log (min t₀ (τ^2)) +
        j*(Real.log 2+3*Real.log L) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ : (0 : ℝ) < L := by linarith
  have hpow : (L : ℝ)^(-(3*(j : ℤ))) ≤ 1 :=
    zpow_le_one_of_nonpos₀ hL' (by omega)
  have hpow₀ : 0 < (L : ℝ)^(-(3*(j : ℤ))) := by positivity
  let m := min t₀ (τ^2)
  have hm : 0 < m := lt_min ht₀ (by positivity)
  have hlow : m * (L : ℝ)^(-(3*(j : ℤ))) ≤ reverseAccuracy L τ t₀ j := by
    apply le_min
    · exact (mul_le_of_le_one_right hm.le hpow).trans (min_le_left _ _)
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hpow₀.le
  have hη' : 0 < reverseTolerance η j := by unfold reverseTolerance; positivity
  have hh := Real.log_le_log (mul_pos hη' (mul_pos hm hpow₀))
    (mul_le_mul_of_nonneg_left hlow hη'.le)
  rw [Real.log_mul hη'.ne' (mul_pos hm hpow₀).ne', Real.log_mul hm.ne' hpow₀.ne',
    Real.log_zpow] at hh
  have heta : Real.log (reverseTolerance η j) =
      Real.log (η/32) - j*Real.log 2 := by
    rw [reverseTolerance, show η * (2:ℝ)^(-(j:ℤ)) / 32 =
      (η/32) * (2:ℝ)^(-(j:ℤ)) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_zpow]
    push_cast
    ring
  rw [heta] at hh
  change -Real.log _ ≤ -Real.log _ - Real.log m + _
  push_cast at hh
  linarith

/-- The reverse expansion in parent lattice units is bounded by a constant times
the inverse parent spacing. -/
theorem reverseWidth_le_scaled {L : ℕ} (hL : 2 ≤ L) {η τ t₀ C₀ M : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (ht₀ : 0 < t₀) (hC₀ : 0 ≤ C₀) (hM : 1 ≤ M) :
    ∃ W : ℝ, 0 < W ∧ ∀ (j : ℕ) {X : Type} (A : Finset X),
      (A.card : ℝ) ≤ (2*M+3)^2*((L : ℝ)^j)^2 →
      (reverseWidth C₀ (reverseTolerance η (j+1)) (reverseAccuracy L τ t₀ (j+1)) A : ℝ) ≤
        W*(L : ℝ)^j := by
  let U := Real.log (2+(2*M+3)^2) - Real.log (η/32) - Real.log (min t₀ (τ^2))
  let V := Real.log 2 + 5*Real.log L
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ : (0 : ℝ) < L := by linarith
  have hlogL := Real.log_nonneg hL'
  have hV : 0 ≤ V := by dsimp [V]; linarith [Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ))]
  have hj (j : ℕ) : (j : ℝ)+1 ≤ (L : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hb : (2 : ℝ) ≤ L := by exact_mod_cast hL
      rw [Nat.cast_succ, pow_succ]
      have hh := mul_le_mul ih hb (by norm_num) (by positivity : 0 ≤ (L : ℝ)^j)
      linarith
  refine ⟨1+C₀*(1+|U|+V), by positivity, fun j X A hA => ?_⟩
  have hp : 1 ≤ (L : ℝ)^j := one_le_pow₀ hL'
  have hnum : 2+(A.card : ℝ) ≤ (2+(2*M+3)^2)*(L : ℝ)^(2*j) := by
    rw [mul_comm 2 j, pow_mul]
    nlinarith [one_le_pow₀ hp (n := 2)]
  have hlogNum := Real.log_le_log (by positivity : 0 < 2+(A.card : ℝ)) hnum
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat] at hlogNum
  have hε : 0 < reverseTolerance η (j+1) := by unfold reverseTolerance; positivity
  have ha : 0 < reverseAccuracy L τ t₀ (j+1) := by
    unfold reverseAccuracy
    exact lt_min ht₀ (by positivity)
  have hlog : Real.log ((2+(A.card : ℝ))/
        (reverseTolerance η (j+1)*reverseAccuracy L τ t₀ (j+1))) ≤ |U|+(j+1)*V := by
    rw [Real.log_div (by positivity) (mul_pos hε ha).ne']
    have hh := log_reverse_scale hL hη hτ ht₀ (j+1)
    push_cast at hh ⊢
    dsimp [U, V] at *
    nlinarith [le_abs_self U]
  unfold reverseWidth
  have hbound : C₀*(1+Real.log ((2+(A.card : ℝ))/
        (reverseTolerance η (j+1)*reverseAccuracy L τ t₀ (j+1)))) ≤
        C₀*((1+|U|+V)*(L : ℝ)^j) := by
      apply mul_le_mul_of_nonneg_left _ hC₀
      calc
        _ ≤ 1+|U|+((j : ℝ)+1)*V := by linarith
        _ ≤ (1+|U|)*(L : ℝ)^j + V*(L : ℝ)^j := by
          linarith [le_mul_of_one_le_right (show 0 ≤ 1+|U| by positivity) hp,
            mul_le_mul_of_nonneg_right (hj j) hV]
        _ = _ := by ring
  have hceil := Nat.ceil_mono hbound
  have hceil' : (⌈C₀*(1+Real.log ((2+(A.card : ℝ))/
      (reverseTolerance η (j+1)*reverseAccuracy L τ t₀ (j+1))))⌉₊ : ℝ) ≤
      (⌈C₀*((1+|U|+V)*(L : ℝ)^j)⌉₊ : ℝ) := by exact_mod_cast hceil
  have hround := Nat.ceil_lt_add_one (show 0 ≤ C₀*((1+|U|+V)*(L : ℝ)^j) by positivity)
  exact hceil'.trans (hround.le.trans (by nlinarith))

end SigmaModel.DelRefinementEstimates
