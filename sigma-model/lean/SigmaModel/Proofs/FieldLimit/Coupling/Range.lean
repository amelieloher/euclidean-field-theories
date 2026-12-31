module

public import SigmaModel.Statements.FieldLimit.Coupling
public import SigmaModel.Statements.FieldLimit.Scale
public import SigmaModel.Proofs.FieldLimit.IncrementValues.Scales
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.UpperProfile.Scales

/-! # Range choices for the coupling window, L7883–L7906 and L8181–L8186. -/

public section

namespace SigmaModel.FieldCouplingProof

/-- Enlarging the range thresholds preserves every field input. -/
theorem fieldRange_mono {n R : ℕ} {a β₀ β₁ M M' β r B : ℝ}
    (hb : β₀ ≤ β₁) (hM : M ≤ M')
    (h : IsFieldRange n a β₁ M' β R r B) : IsFieldRange n a β₀ M β R r B :=
  ⟨hb.trans h.1, h.2.1, h.2.2.1, hM.trans h.2.2.2.1, hM.trans h.2.2.2.2.1,
    h.2.2.2.2.2⟩

/-- A dyadic grid size can exceed any finite set of lower thresholds. -/
theorem exists_dyadic_ge (N : ℕ) : ∃ L, N ≤ L ∧ IsDyadic L := by
  refine ⟨2 ^ N, ?_, ⟨N, rfl⟩⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ) ^ N := by positivity
    omega

/-- A single range threshold gives both a prescribed lower bound for the
field side and the smooth-direction stiffness condition throughout the prefix. -/
theorem field_range_geometry (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 4 ≤ L)
    (hscale : FieldScale.Stmt) (c A : ℝ) (hc : 0 < c) (hA : 1 ≤ A)
    (ρ : ℝ → ℝ) (hρ : IsMobMollifier ρ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (β r B : ℝ), M ≤ r → M ≤ B → IsRemaining n β r B →
      ∃ S : ℕ → ℝ, (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) ∧
        A ≤ fieldSide L r B ∧
        ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S (fieldLevel L r B)) := by
  let M := max (max 2 (A ^ 6)) (1 + (6 * c) ^ 3)
  have hA₆ : A ≤ A ^ 6 := by
    calc
      A = A ^ 1 := by simp
      _ ≤ A ^ 6 := pow_le_pow_right₀ hA (by norm_num)
  refine ⟨M, by
    dsimp [M]
    exact le_trans (by norm_num) (le_max_left _ _ |>.trans (le_max_left _ _)), ?_⟩
  intro β r B hr hB hrem
  have h2 : 2 ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  obtain ⟨C, hC, hs⟩ := hscale n hn
  obtain ⟨_, hm, _, b, hb, _, hBb, _, _⟩ := hs L (by omega) 2 le_rfl β r B h2 hrem
  obtain ⟨S, _, hk, hS⟩ := FieldIncrementValuesAux.remaining_grid hn (by omega : 2 ≤ L) hb
  have hB₆ : A ^ 6 ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hAr : A ≤ r := hA₆.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hr))
  have hAb : A ≤ B ^ (1 / 6 : ℝ) := by
    calc
      A = (A ^ 6) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ A)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hB₆ (by norm_num)
  have hside := (le_min hAr hAb).trans hm
  have hprefix (i : ℕ) (hi : i ≤ fieldLevel L r B) : B ≤ S i := by
    have hh := SpinPredictionBounds.remaining_anti hn (by omega : 2 ≤ L) (hS i hi)
      (hS (fieldLevel L r B) le_rfl) hi
    rw [hk] at hh
    exact hBb.trans hh
  have hsmall (i : ℕ) (hi : i ≤ fieldLevel L r B) :
      1 < S i ∧ 3 * c * mobEpsilon (S i) < 1 / 2 := by
    have hBi := hprefix i hi
    have hpos : 0 < S i := by linarith
    have hbig : (6 * c) ^ 3 < S i := by
      have : 1 + (6 * c) ^ 3 ≤ S i := (le_max_right _ _).trans (hB.trans hBi)
      linarith
    refine ⟨by linarith, ?_⟩
    have he := MobUpperProfile.epsilon_cube hpos
    have hep : 0 < mobEpsilon (S i) := Real.rpow_pos_of_pos hpos _
    by_contra! hbad
    have hmul : 1 ≤ 6 * c * mobEpsilon (S i) := by linarith
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hmul 3
    have hlt := mul_lt_mul_of_pos_right hbig (pow_pos hep 3)
    rw [mul_comm (S i)] at hlt
    rw [he] at hlt
    rw [mul_pow] at hcube
    nlinarith
  exact ⟨S, hS, hside, (MobDirectionSmooth.proof n L (by omega) ρ hρ c hc S _
    hsmall).1⟩

end SigmaModel.FieldCouplingProof
