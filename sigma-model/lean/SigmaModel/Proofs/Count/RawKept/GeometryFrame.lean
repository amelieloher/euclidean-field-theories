module

public import SigmaModel.Statements.Count.NearParts

/-! Geometry of the reference patterns at fixed remaining depth (L7060–L7073). -/

public section

namespace SigmaModel.CountRawKept

/-- The two grids are the same ordinary grid at every positive level. -/
theorem geometry_frame :
    CountContinuityFrame fun {n} {_ _} _ T V _Cl φ L H _P _D _W _K _ =>
      3 ≤ n ∧ 2 ≤ L ∧ 1 < H ∧
      ∀ i, 0 < i → T.formal.grid i = ordinaryGrid φ L ∧ V.formal.grid i = ordinaryGrid φ L := by
  intro n hn φ hφ Cl hCl
  refine ⟨2, 1, one_pos, ?_⟩
  intro L hL hL' he T V hT hV σ a C ρ ha hC hρ hρ' hco hd
  refine ⟨1, le_rfl, fun W hW => ⟨1, le_rfl, fun K hK => ⟨3, 1001,
    le_rfl, by norm_num, fun C' hC' P D hP hD => ⟨2, by norm_num, ?_⟩⟩⟩⟩
  intro H hH e v hf
  refine ⟨hn, hL', by linarith, ?_⟩
  intro i hi
  rw [hT.2.1, hV.2.1]
  cases i with
  | zero => omega
  | succ i => exact ⟨rfl, rfl⟩

/-- Fixed positive remaining depth gives a strictly positive walk scale. -/
theorem stepM_positive {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H : ℝ}
    (hH : 1 < H) (k : ℕ) : 1 ≤ stepM n L H k := by
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) hl) (by positivity)
  have hh : 1 < stepH n L H k := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) k)]
  exact Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (sq_pos_of_pos (Real.log_pos hh)))

end SigmaModel.CountRawKept
