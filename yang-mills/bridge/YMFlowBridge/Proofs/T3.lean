import YMFlowBridge.Statements.Params

/-!
# Proof of T3

The floor `max 20 (4 (M+1))` is a positive multiple of four. For a multiple `L'` of it, `v = L'/4 - M - 1`
has period `4 (M + v + 1) = L'` (`PrefixFamily.periods`), and the denominator of the schedule at level `i ≤ nn`
is `bⁱ` because the blocks below `nn` are `b` (`PrefixFamily.block`).
-/

namespace Bridge.T3

open YM YM.RG YM.RG.Supply

theorem denominator_eq {n : ℕ} {p : Sheet (G n)} {b : Lattice.Side} (F : HS.PrefixFamily p b) (nn : ℕ) :
    ∀ i, i ≤ nn → (((F.levels nn).S.denominator i : ℕ+) : ℕ) = b.val ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hb := F.block nn k (by omega)
    rw [Schedule.denominator, PNat.mul_coe, ih (by omega), hb, pow_succ]

theorem proof : ∀ n : ℕ, T3.Stmt n := by
  intro n p b F
  have hM : 0 < periodFloor F ∧ 4 ∣ periodFloor F := by
    unfold periodFloor
    constructor <;> omega
  refine ⟨hM.1, hM.2, ?_⟩
  intro nn L' hdvd
  have hle : periodFloor F ≤ (L' : ℕ) := Nat.le_of_dvd L'.pos hdvd
  have h4 : 4 ∣ (L' : ℕ) := hM.2.trans hdvd
  have hfl : 4 * (F.M + 1) ≤ periodFloor F := by unfold periodFloor; omega
  have hper : (((F.levels nn).S.period ((L' : ℕ) / 4 - F.M - 1) : ℕ+) : ℕ) = L' := by
    rw [F.periods nn]
    omega
  refine ⟨(L' : ℕ) / 4 - F.M - 1, hper, ?_⟩
  intro i hi
  rw [Schedule.side, PNat.mul_coe, hper, denominator_eq F nn i hi, mul_comm]

end Bridge.T3
