module

public import SigmaModel.Statements.FieldLimit.Scale

/-! # FieldValueApprox (L7906–L7911)

Extract the single-cell window from the field comparison patch.
-/

public section

namespace SigmaModel.FieldValueProof

theorem cell_window (hpatch : FieldPatch.Stmt) {n L : ℕ} (hn : 3 ≤ n)
    (hL : 4 ≤ L) (hdy : IsDyadic L) {H a Pper : ℝ} (hH : 2 ≤ H)
    (ha : 0 < a) (hPper : 1 ≤ Pper) :
    ∃ B₀ : ℝ, H ≤ B₀ ∧ ∀ {β r B : ℝ} {R : ℕ}, B₀ ≤ B →
      IsRemaining n β r B → 3 ≤ R → a * rBeta n β ≤ R →
      ∀ {b : ℝ}, IsRemaining n β ((L : ℝ) ^ fieldLevel L r B) b →
      ∃ P : ℕ, 3 ≤ P ∧ IsDyadic P ∧ (R : ℝ) / Real.sqrt 2 ≤ P ∧
        (P : ℝ) ≤ Real.sqrt 2 * R ∧ 4 * L ^ fieldLevel L r B ≤ R ∧
        MobRectWindow L (gridTop n L H β) (fieldLevel L r B) P P b Pper := by
  obtain ⟨B₀, hB₀, patch⟩ := hpatch n L hn hL hdy H a Pper hH ha hPper
  refine ⟨B₀, hB₀, ?_⟩
  intro β r B R hB hrem hR hRa b hb
  obtain ⟨P, hP, hPd, hlo, hhi, J, a₀, o, hJ, hJN, hmargin, _, hdvd, hsize, _, _⟩ :=
    patch β r B hB hrem R hR hRa
  let k := fieldLevel L r B
  let j := k + ⌈Real.log (100 * fieldSide L r B ^ 2) / Real.log L⌉₊
  have hkj : k ≤ j := Nat.le_add_right _ _
  have hkJ : k < J := hkj.trans_lt hJ
  have hkN : k ≤ gridTop n L H β := hkJ.le.trans hJN
  have hpow : L ^ k ≤ L ^ J := Nat.pow_le_pow_right (by omega) hkJ.le
  have hpow' : L ^ (k + 1) ≤ L ^ J := Nat.pow_le_pow_right (by omega) hkJ
  rw [pow_succ] at hpow'
  have hJP : L ^ J ≤ P := Nat.le_of_dvd (by omega) hdvd
  have hs : 2 * L ^ k ≤ P := by
    calc
      _ ≤ L ^ k * L := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hpow'.trans hJP
  have hfit : 4 * L ^ k ≤ R := by omega
  have hfitP : L ^ k ≤ P := by omega
  refine ⟨P, hP, hPd, hlo, hhi, hfit, hkN, hP, hP, hs, hfitP, ?_⟩
  exact ⟨J, hmargin k hkj b hb⟩

end SigmaModel.FieldValueProof
