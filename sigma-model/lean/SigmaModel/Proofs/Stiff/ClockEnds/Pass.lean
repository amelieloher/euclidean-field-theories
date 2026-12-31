module

public import SigmaModel.Defs.Compact.Tests

/-! The chord bound on the support of the terminal pass (P2:L1463–1469). -/

public section

namespace SigmaModel.Compact

/-- A positive terminal pass places the bond chord below twice the larger threshold
divided by the mesh. -/
theorem chord_lt_of_terminalPass_pos {R n mesh : ℕ} {a₁ a₂ : ℝ} {cut : PassProfile 1 2}
    {q : Config (Site R R) n} {e : Bond R} (hmesh : 0 < mesh) (ha₁ : 0 < a₁)
    (ha₂ : a₁ ≤ a₂) (he : 0 < terminalPass mesh a₁ a₂ cut q e) :
    chord q e < 2 * a₂ / mesh := by
  let a := if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis mesh R
    then a₁ else a₂
  change 0 < cut.f (mesh * chord q e / a) at he
  have ha : 0 < a ∧ a ≤ a₂ := by
    dsimp [a]
    split_ifs <;> first | exact ⟨ha₁, ha₂⟩ | exact ⟨ha₁.trans_le ha₂, le_rfl⟩
  have hc : (mesh : ℝ) * chord q e / a < 2 := by
    by_contra! h
    rw [cut.zero _ h] at he
    exact (lt_irrefl _ he)
  have hm : 0 < (mesh : ℝ) := Nat.cast_pos.mpr hmesh
  apply (lt_div_iff₀ hm).mpr
  linarith [(div_lt_iff₀ ha.1).mp hc, ha.2]

end SigmaModel.Compact
