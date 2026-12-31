module

public import SigmaModel.Statements.Excess.Spectral

/-! Evaluation and integer ratio for CountSlope and CountInitialWidth (L7115–L7119,
L7241–L7244). -/

public section

namespace SigmaModel.CountSlopeAux

section
variable {n : ℕ} (D : CountFamily n) (p : ℝ → ℝ) {β : ℝ} (hβ : 0 < β)
  {w : ℕ} (hw : 3 ≤ w)
include hβ hw
theorem famG (t : ℝ) : D.g p β t w = (D β hβ w hw).realExcess (p β) t := by
  simp [CountFamily.g, CountFamily.eval, hβ, hw]
theorem famS (t : ℝ) : D.s β t w = (D β hβ w hw).excited t := by
  simp [CountFamily.s, CountFamily.eval, hβ, hw]
theorem famA : D.a p β w = (D β hβ w hw).rate (p β) := by
  simp [CountFamily.a, CountFamily.eval, hβ, hw]
end

/-- The ratio is independent of the choice of spectra, at even widths. -/
theorem ratio_congr (hreal : CountRealTime.Stmt) {n : ℕ} (hn : 3 ≤ n) (D D' : CountFamily n)
    {β q : ℝ} (hβ : 0 < β) (hq : IsPressure n β q) {b : ℕ} (hb : 8 ≤ b) (he : Even b) :
    D.ratio β ((b : ℝ) / 2) b = D'.ratio β ((b : ℝ) / 2) b := by
  obtain ⟨e, rfl⟩ := he
  have he4 : 4 ≤ e := by omega
  have : NeZero (e + e) := ⟨by omega⟩
  have : NeZero e := ⟨by omega⟩
  have key (E : CountFamily n) : E.ratio β (((e + e : ℕ) : ℝ) / 2) (e + e) =
      2 * excess n β q e (e + e) - excess n β q (e + e) (e + e) := by
    let S := E β hβ (e + e) (by omega)
    have h := (hreal n hn β q hβ hq (e + e) (by omega) S).2.2.2.2.2.2
    have h1 := h e (by omega)
    have h2 := h (e + e) (by omega)
    unfold CountFamily.ratio
    rw [famS E hβ (by omega : 3 ≤ e + e), famS E hβ (by omega : 3 ≤ e + e), ← h1, ← h2]
    unfold CountSpectrum.realExcess
    have e1 : ((e + e : ℕ) : ℝ) / 2 = e := by push_cast; ring
    have e2 : 2 * (((e + e : ℕ) : ℝ) / 2) = ((e + e : ℕ) : ℝ) := by ring
    rw [e2, e1]
    push_cast
    ring
  rw [key D, key D']

end SigmaModel.CountSlopeAux
