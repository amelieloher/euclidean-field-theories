module

public import SigmaModel.Proofs.Step.RawError.High
public import SigmaModel.Proofs.Step.RawError.Low

/-! RawErrorPieces, three separate anchored error budgets, L2008–L2010, L2064–L2114. -/

public section

namespace SigmaModel

open RawError

theorem RawErrorPieces.proof : RawErrorPieces.Stmt := by
  intro hE hC hM hK hT _hA hL hN hI hG hF _hAbs hOut hSingles hS hFold hReg hBall hAway
    n Cl s hn hc hs
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Cs, hCs, hTr⟩ := transferBounds hC hS n Cl s hn hc hs
  have hHi := highBounds hE hS n Cl s hn hc hs
  have hLo := lowBounds n Cl s hn hc hs hM hK hT hS hReg hFold hBall hOut hSingles hG hF
    hAway hL hN hI hE
  refine ⟨Cs, hCs, ?_⟩
  have hHT := ForBulk.and hn2 hHi hTr ?_ ?_
  rotate_left
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO ⟨hS, hL, hN⟩
    exact ⟨hS, hL, hN.mono (div_le_div_of_nonneg_right
      (hX.error_le hm (by linarith) hKK (by positivity)) (by norm_num))⟩
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h
    exact h
  have hAll := ForBulk.and hn2 hHT hLo ?_ ?_
  rotate_left
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO ⟨⟨hS, hL, hN⟩, hTr⟩
    exact ⟨⟨hS, hL, hN.mono (div_le_div_of_nonneg_right
      (hX.error_le hm (by linarith) hKK (by positivity)) (by norm_num))⟩, hTr⟩
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hKK hO h e v hf
    exact ⟨(h e v hf).1, (h e v hf).2.mono (div_le_div_of_nonneg_right
      (hX.error_le hm (by linarith) hKK (by positivity)) (by norm_num))⟩
  refine Uniformly.mono hn2 hAll ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨⟨⟨hS, hL, hN⟩, hTr, hTrN⟩, hLo⟩ := h 𝕜 G G' D X r δ κ w hO
  exact ⟨hS, hL, hN, hTr, hTrN, hLo⟩

end SigmaModel
