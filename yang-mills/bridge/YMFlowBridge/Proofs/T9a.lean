import YMFlowBridge.Statements.Flow

/-!
# Proof of T9a

The prefix family carries `ready : ∀ N v, (R n).Issues N v`. Its field `initial` gives, for every `β` in the band of the top
level, a representative `F β` with coefficient `β`, `Lives` and `Starter`; `Starter.raw` is Wilson's density.
-/

namespace Bridge.T9a

open YM YM.RG

theorem proof (n : ℕ) : T9a.Stmt n := by
  intro p b F nn v β hβ
  obtain ⟨Fc, -, hF⟩ := (F.ready nn nn v).initial
  obtain ⟨hb, hl, hs⟩ := hF β hβ
  refine ⟨Fc β, hb, ?_, hl⟩
  rw [hs.raw, hb]

end Bridge.T9a
