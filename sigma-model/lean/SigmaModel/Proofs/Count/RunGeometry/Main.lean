module

public import SigmaModel.Statements.Count.Chain

/-! # CountRunGeometry (L6899, L7060)

The remaining-depth lattices scale by the ordinary block side. A uniform
margin follows from a bound on the window radii at all remaining depths.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem depth_le_pow {L : ℕ} (hL : 2 ≤ (L : ℝ)) (j : ℕ) :
    (j : ℝ) + 1 ≤ (L : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ']
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    calc
      (j : ℝ) + 1 + 1 ≤ 2 * ((j : ℝ) + 1) := by linarith
      _ ≤ (L : ℝ) * ((j : ℝ) + 1) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ ≤ (L : ℝ) * (L : ℝ) ^ j := mul_le_mul_of_nonneg_left ih (by positivity)

private theorem stepM_le_scaled {n L : ℕ} {H : ℝ} (hn : 3 ≤ n)
    (hL : 2 ≤ (L : ℝ)) (hH : 1 < H) (j : ℕ) :
    (stepM n L H j : ℝ) ≤ (4 * (H + stiffGamma n L) + 1) * (L : ℝ) ^ j := by
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    unfold stiffGamma
    positivity [Real.log_nonneg (show (1 : ℝ) ≤ L by linarith),
      show 0 ≤ (n : ℝ) - 2 by linarith]
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hHj : 1 ≤ stepH n L H j := by
    unfold stepH
    linarith [mul_nonneg hγ hj]
  have hlinear : stepH n L H j ≤ (H + stiffGamma n L) * (L : ℝ) ^ j := by
    calc
      stepH n L H j ≤ (H + stiffGamma n L) * ((j : ℝ) + 1) := by
        unfold stepH
        nlinarith [mul_nonneg (show 0 ≤ H by linarith) hj]
      _ ≤ _ := mul_le_mul_of_nonneg_left (depth_le_pow hL j) (by linarith)
  have hlog : Real.log (stepH n L H j) ≤ 2 * Real.sqrt (stepH n L H j) := by
    have h := Real.log_le_rpow_div (show 0 ≤ stepH n L H j by linarith)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hsq := pow_le_pow_left₀ (Real.log_nonneg hHj) hlog 2
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ stepH n L H j)] at hsq
  have hpow : 1 ≤ (L : ℝ) ^ j := one_le_pow₀ (by linarith)
  calc
    (stepM n L H j : ℝ) ≤ 4 * stepH n L H j + 1 := by
      unfold stepM
      linarith [Nat.ceil_lt_add_one (sq_nonneg (Real.log (stepH n L H j)))]
    _ ≤ (4 * (H + stiffGamma n L) + 1) * (L : ℝ) ^ j := by
      linarith

private theorem remaining_isCoarse (φ : ℝ → ℝ) (L : ℕ)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (j : ℕ) :
    Periods.IsCoarse (ordinaryGrid φ L) (remainingPeriods L D (j + 1))
      (remainingPeriods L D j) := by
  intro x
  change (↑x : CountRemaining L D (j + 1)) = 0 ↔
    ∃ Y : Lattice, (↑Y : CountRemaining L D j) = 0 ∧ x = (ordinaryGrid φ L).mat *ᵥ Y
  simp only [QuotientAddGroup.eq_zero_iff]
  have hm : (ordinaryGrid φ L).mat = (L : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ordinaryGrid, StepGrid.mat]
  rw [← mem_periodLattice_mul, hm, smul_mul_smul_comm, one_mul, ← pow_succ']

private theorem remaining_long (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    {D : Matrix (Fin 2) (Fin 2) ℤ} {w : ℝ}
    (h : (Periods.ofSubgroup (Bg.periodLattice D)).Long w) (j : ℕ) :
    (remainingPeriods L D j).Long ((L : ℝ) ^ j * w) := by
  induction j with
  | zero =>
    intro z hz hp
    change (↑z : CountRemaining L D 0) = 0 at hp
    have hm := (QuotientAddGroup.eq_zero_iff z).mp hp
    change z ∈ Bg.periodLattice (((L : ℤ) ^ 0) • D) at hm
    simp only [pow_zero, one_smul] at hm
    have hp' : (Periods.ofSubgroup (Bg.periodLattice D)).proj z = 0 :=
      (QuotientAddGroup.eq_zero_iff z).mpr hm
    simpa only [pow_zero, one_mul] using h z hz hp'
  | succ j ih =>
    have hc := remaining_isCoarse φ L D j
    have h' := (hc.long_iff (ordinaryGrid_isLawful φ hL) ((L : ℝ) ^ j * w)).mpr ih
    simpa only [ordinaryGrid, pow_succ', mul_assoc] using h'

theorem CountRunGeometry.proof : CountRunGeometry.Stmt := by
  intro n L hn hL φ _ H C hH hC
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  let A := 4 * (H + stiffGamma n L) + 1
  refine ⟨max 3 (C * A), le_max_left _ _, ?_⟩
  intro D _ hD j
  refine ⟨remaining_long φ (by omega) hD j, ?_, remaining_isCoarse φ L D j⟩
  calc
    C * stepM n L H j ≤ C * (A * (L : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left (stepM_le_scaled hn hL' hH j) (by linarith)
    _ = (L : ℝ) ^ j * (C * A) := by ring
    _ ≤ (L : ℝ) ^ j * max 3 (C * A) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end SigmaModel
