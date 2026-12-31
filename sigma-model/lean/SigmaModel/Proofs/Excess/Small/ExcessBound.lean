module

public import SigmaModel.Statements.Excess.Spectral

/-! `CountExcessBound.Stmt`, L7121–L7124.
-/

public section

namespace SigmaModel

theorem CountExcessBound.proof : CountExcessBound.Stmt := by
  intro g hg b hb t w hbt hbw h0
  refine ⟨h0, ?_⟩
  obtain ⟨h1, _, h3⟩ := hg
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have e1 := (h1 w (by omega)).2 (Set.mem_Ici.2 hb2) (Set.mem_Ici.2 (hb2.trans hbt)) hbt
  have e2 := h3 b hb (Set.mem_Ici.2 hb) (Set.mem_Ici.2 (hb.trans hbw)) hbw
  have := e1.trans e2
  dsimp only at this
  rw [div_le_iff₀ (mul_pos (hb0.trans_le hbt) hw0)] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end SigmaModel
