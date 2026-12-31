module

public import SigmaModel.Defs.Mass.Local
public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! Geometry for the angle nondegeneracy proof, L6257–L6269 and L6349. -/

public section

namespace SigmaModel.MassNondegenerate

open Filter

/-- At fixed enlargement, large remaining stiffness embeds the rotation box. -/
theorem box_threshold {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) (h : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {β b : ℝ} {j R : ℕ},
      IsRemaining n β ((L : ℝ) ^ j) b → T ≤ b →
      a * rBeta n β ≤ R → 4 * (L ^ h * L ^ j + 2) ≤ R := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_logLength hn).eventually_ge_atTop
      (Real.log (4 * ((L : ℝ) ^ h + 2) / a)))
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro β b j R hb hTb hR
  have hs := hT b (le_trans (le_max_right _ _) hTb)
  have hpos : 0 < 4 * ((L : ℝ) ^ h + 2) / a := by positivity
  have he := Real.exp_le_exp.mpr hs
  rw [Real.exp_log hpos] at he
  have hmul := (div_le_iff₀ ha).mp he
  have hidentity : rBeta n β = (L : ℝ) ^ j * Real.exp (logLength n b) := by
    rw [rBeta, ← Real.exp_log (pow_pos hLr j), ← Real.exp_add]
    congr 1
    rw [hb.2.2.2]
    ring
  have hp : 1 ≤ (L : ℝ) ^ j := hb.1
  have hh := mul_le_mul_of_nonneg_left hmul (pow_nonneg hLr.le j)
  rw [hidentity] at hR
  exact_mod_cast (show 4 * ((L : ℝ) ^ h * (L : ℝ) ^ j + 2) ≤ (R : ℝ) by
    nlinarith [show 0 ≤ (L : ℝ) ^ j - 1 by linarith])


/-- The long-box profile equals one on the first cell and zero on the distant cell. -/
theorem profile_cells {R ℓ M : ℕ} [NeZero R] (hℓ : 0 < ℓ) (hM : 64 * ℓ ≤ M)
    (hR : 4 * (M + 2) ≤ R) (o : Site R R) :
    (∀ d : MobOffset ℓ, mobSite o d ∈ massRotationBox o ℓ M ∧
      massRotationProfile o ℓ M (mobSite o d) = 1) ∧
    (∀ d : MobOffset ℓ, massRotationProfile o ℓ M
      (mobSite (o + ((M : ZMod R), 0)) d) = 0) := by
  have hval (i : ℕ) (hi : 2 * i ≤ R) (hi' : i < R) :
      (i : ZMod R).valMinAbs = (i : ℤ) := by
    cases R with
    | zero => omega
    | succ R =>
      change (if (i : ZMod (R+1)).val ≤ (R+1)/2 then
        ((i : ZMod (R+1)).val : ℤ) else ((i : ZMod (R+1)).val : ℤ) - (R+1)) = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi', ite_eq_left (by omega)]
  have hℓM : ℓ ≤ M := by omega
  constructor
  · intro d
    let s := (M - ℓ) / 2
    have hs : s + ℓ ≤ M := by dsimp [s]; omega
    have hx : mobSite o d ∈ massRotationBox o ℓ M := by
      unfold massRotationBox
      apply CostTuples.mem_square_coords.mpr
      refine ⟨s + d.1.val, by omega, s + d.2.val, by omega, ?_⟩
      unfold mobSite CostTuples.squareCorner
      rw [Nat.cast_add, Nat.cast_add]
      change o + _ = o - ((s : ZMod R), (s : ZMod R)) + _
      rw [sub_eq_add_neg, add_assoc, ← Prod.mk_add_mk]
      abel
    refine ⟨hx, ?_⟩
    unfold massRotationProfile
    rw [ite_eq_left hx]
    simp only [mobSite, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    have hi := hval d.1.val (by omega) (by omega)
    have hj := hval d.2.val (by omega) (by omega)
    rw [hi, hj]
    unfold massLogProfile
    apply ite_eq_left
    simp only [Int.cast_natCast, max_le_iff, abs_le]
    have h1 : (d.1.val : ℝ) < ℓ := by exact_mod_cast d.1.isLt
    have h2 : (d.2.val : ℝ) < ℓ := by exact_mod_cast d.2.isLt
    have h3 : (0 : ℝ) ≤ d.1.val := by positivity
    have h4 : (0 : ℝ) ≤ d.2.val := by positivity
    have h5 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    constructor <;> constructor <;> linarith
  · intro d
    unfold massRotationProfile
    split
    · simp only [mobSite, Prod.fst_add, Prod.snd_add, add_assoc, add_sub_cancel_left,
        zero_add, ← Nat.cast_add]
      have hi := hval (M + d.1.val) (by omega) (by omega)
      have hj := hval d.2.val (by omega) (by omega)
      rw [hi, hj]
      have hMℓ : (64 : ℝ) * ℓ ≤ M := by exact_mod_cast hM
      have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
      have hr : (M : ℝ) / 4 ≤ max
          (|((M + d.1.val : ℕ) : ℝ) - ((ℓ : ℝ) - 1) / 2|)
          (|(d.2.val : ℝ) - ((ℓ : ℝ) - 1) / 2|) := by
        refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (le_abs_self _)
        push_cast
        linarith [show (0 : ℝ) ≤ d.1.val by positivity]
      unfold massLogProfile
      push_cast at hr ⊢
      rw [ite_eq_right (by linarith), ite_eq_left hr]
    · rfl

end SigmaModel.MassNondegenerate
