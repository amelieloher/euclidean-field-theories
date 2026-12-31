module

public import SigmaModel.Proofs.FieldLimit.Patch.Patch

/-! FieldValueGamma (L7906–L7910): the comparison window also bounds the
diameter of all localized microscopic reads. -/

public section

namespace SigmaModel.FieldValueGamma

open Real

theorem patch_window {n L : ℕ} (hn : 3 ≤ n) (hL : 4 ≤ L) (hdy : IsDyadic L)
    {H a Pper : ℝ} (hH : 2 ≤ H) (ha : 0 < a) (hPper : 1 ≤ Pper) :
    ∃ B₀ : ℝ, H ≤ B₀ ∧ ∀ {β r B : ℝ} {R : ℕ}, B₀ ≤ B →
      IsRemaining n β r B → 3 ≤ R → a * rBeta n β ≤ R →
      ∀ {b : ℝ}, IsRemaining n β ((L : ℝ) ^ fieldLevel L r B) b →
      ∃ P : ℕ, 3 ≤ P ∧ IsDyadic P ∧ (R : ℝ) / Real.sqrt 2 ≤ P ∧
        (P : ℝ) ≤ Real.sqrt 2 * R ∧ 4 * L ^ fieldLevel L r B ≤ R ∧
        8 * fieldSide L r B ^ 2 * (L : ℝ) ^ fieldLevel L r B < R ∧
        MobRectWindow L (gridTop n L H β) (fieldLevel L r B) P P b Pper := by
  obtain ⟨B₁, hB₁, patch⟩ := FieldPatch.proof n L hn hL hdy H a Pper hH ha hPper
  obtain ⟨C, B₂, hC, hB₂, ancestor⟩ := FieldAncestor.proof n L hn hL hdy H hH
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left ..), ?_⟩
  intro β r B R hB hrem hR hRa b hb
  obtain ⟨P, hP, hPd, hlo, hhi, J, a₀, o, hJ, hJN, hmargin, _, hdvd, hsize, _, _⟩ :=
    patch β r B ((le_max_left ..).trans hB) hrem R hR hRa
  let k := fieldLevel L r B
  let m := fieldSide L r B
  let j := k + ⌈log (100 * m ^ 2) / log L⌉₊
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
  have hh := (ancestor β r B ((le_max_right ..).trans hB) hrem).2.1
  change 100 * m ^ 2 ≤ (L : ℝ) ^ (j-k) at hh
  have hjpow : (L : ℝ) ^ j ≤ (L : ℝ) ^ J :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hJ.le
  have hsize' : (L : ℝ) ^ J < R := by
    exact_mod_cast (show L ^ J < R by omega)
  have hbig : 100 * m ^ 2 * (L : ℝ) ^ k ≤ (L : ℝ) ^ J := by
    calc
      _ ≤ (L : ℝ) ^ (j-k) * (L : ℝ) ^ k := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = (L : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hkj]
      _ ≤ _ := hjpow
  refine ⟨P, hP, hPd, hlo, hhi, hfit, ?_, hkN, hP, hP, hs, (show L ^ k ≤ P by omega), ?_⟩
  · exact lt_of_le_of_lt (by gcongr; norm_num) (hbig.trans_lt hsize')
  · exact ⟨J, hmargin k hkj b hb⟩

end SigmaModel.FieldValueGamma
