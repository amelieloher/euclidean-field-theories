module

public import SigmaModel.Statements.Count.Common
public import SigmaModel.Statements.Drift.Run
public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Statements.Step.Step

/-!
# t.step in the form of its users

Section 7 takes `OrdinaryRun`, Section 16 takes `CountCommonDensity`. Both follow from `Step` with
`N = gridTop n L H β` and the two bounds of `GridStrength`.
-/

@[expose] public section

namespace SigmaModel

/-- **The run on the ordinary grid** (L2141-L2147, L2640), for Section 7. -/
theorem ordinaryRun (h : Step.Stmt) (hG : GridStrength.Stmt) : OrdinaryRun.Stmt := by
  intro n hn φ _ 𝒞
  obtain ⟨L₀, P₀, Clog, -, -, h⟩ := h n 𝒞 hn
  refine ⟨max L₀ 2, fun L _ hL _ 𝒯 κ C ε σ U h1 h2 _ hT hU => ?_⟩
  obtain ⟨C₀, -, h⟩ := h L ((le_max_left _ _).trans hL) 𝒯 κ C ε σ U h1 hT
    (fun i => .inl (by rw [h2]; rfl)) hU
  refine ⟨C₀, fun C_L hC => ⟨P₀, fun P hP => ⟨Clog * P + 3, fun D hD => ?_⟩⟩⟩
  obtain ⟨H₀, E, hH₀, hE, h⟩ := h C_L hC P D hP (by linarith)
  obtain ⟨H₁, hG⟩ := hG n L hn ((le_max_right _ _).trans hL)
  refine ⟨max H₀ H₁, E, hH₀.trans_le (le_max_left _ _), hE.le, fun H β hH hβ => ?_⟩
  have hβ' := hG H β ((le_max_right _ _).trans hH) hβ
  have hhalf : stepH n L H (gridTop n L H β) / 2 ≤ β := by linarith [hβ'.1, hβ'.2]
  obtain ⟨b, Y, hb, hv, h⟩ := h H β (gridTop n L H β) ((le_max_left _ _).trans hH)
    hhalf hβ'.2
  refine ⟨b, Y, hb, hv, fun i hi hr => ?_, fun j hj hr => (h j hj hr).1⟩
  have h3 := ((h (i + 1) hi fun k hk => hr k (Nat.lt_succ_iff.1 hk)).2 i i.lt_succ_self).1
  refine h3.trans (le_of_eq ?_)
  unfold StepScales.h StepScales.δ stepDelta
  rw [mul_assoc]
  congr 1
  rcases eq_or_ne (stepH n L H (gridTop n L H β - i)) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **The densities on the three grids** (L6763-L6764, L6859-L6927), for Section 16. -/
theorem countCommonDensity (h : Step.Stmt) (hG : GridStrength.Stmt) : CountCommonDensity.Stmt := by
  intro n hn φ _ 𝒞
  obtain ⟨L₀, P₀, Clog, hP₀, hClog, h⟩ := h n 𝒞 hn
  refine ⟨L₀, fun L hL hL2 g T hT σ U hU => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h L hL T.formal _ _ _ σ U hT.1 hT.2.2.2 (fun i => by
    rw [hT.2.1]
    cases i with
    | zero => cases g; exacts [.inl rfl, .inr rfl, .inr rfl]
    | succ i => exact .inl rfl) hU
  refine ⟨C₀, P₀, Clog, hC₀, hP₀, hClog, fun P D hP hD => ?_⟩
  obtain ⟨H₀, E, hH₀, hE, h⟩ := h C₀ le_rfl P D hP hD
  obtain ⟨H₁, hG⟩ := hG n L hn hL2
  refine ⟨max H₀ H₁, E, hH₀.trans_le (le_max_left _ _), hE, fun H β hH hβ => ?_⟩
  have hβ' := hG H β ((le_max_right _ _).trans hH) hβ
  have hhalf : stepH n L H (gridTop n L H β) / 2 ≤ β := by linarith [hβ'.1, hβ'.2]
  obtain ⟨b, Y, hb, hv, h⟩ := h H β (gridTop n L H β) ((le_max_left _ _).trans hH)
    hhalf hβ'.2
  refine ⟨b, Y, hb, (h 0 (Nat.zero_le _) fun i hi => absurd hi i.not_lt_zero).1, fun i hi hr => ?_⟩
  obtain ⟨h1, h2⟩ := h (i + 1) hi fun k hk => hr k (Nat.lt_succ_iff.1 hk)
  exact ⟨h1, (h2 i i.lt_succ_self).1⟩

end SigmaModel

