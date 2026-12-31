module

public import SigmaModel.Defs.Screen.Profiles

/-! x.s1415.slow (L5827–L5835), used in e.scr.hole (L5871–L5886). -/

@[expose] public section

namespace SigmaModel

/-- Sites in tiles retained at level j in the forward chart, starting from level J. -/
noncomputable def screenBoxRetained {t w : ℕ} (X : Finset (Site t w)) (a : Site t w)
    (L J j : ℕ) (s : Site t w → ℝ) : Finset (Site t w) :=
  open Classical in
  X.filter fun x => j ≤ J ∧ (∀ y ∈ costCell a (L ^ j) x, (L ^ j : ℕ) ≤ s y) ∧
    ∀ i ∈ Finset.Ioc j J, ∃ y ∈ costCell a (L ^ i) x, s y < (L ^ i : ℕ)

end SigmaModel
