module

public import SigmaModel.Defs.Compact.Grid

/-!
# A legal grid with a given fine side
A general lemma, used by `ChainEnd` at the last level of a chain (P2:L1463–1469, L5819–5834),
where the schedule has no observation grid.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.ChainEnd

/-- A side of length at least `L² + 3L` is the fine side of a legal grid with block side `L`. -/
theorem exists_legalGrid (L n : ℕ) [NeZero n] (hL : 2 ≤ L) (hn : L * L + 3 * L ≤ n) :
    ∃ coarse : ℕ, ∃ hc : NeZero coarse, (Grid.mk L n coarse inferInstance hc).Legal := by
  have hq : L + 3 ≤ n / L :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.add_mul, Nat.mul_comm 3]; omega)
  have hmod : n - L * (n / L) = n % L := by have := Nat.mod_add_div n L; omega
  have hlt : n % L < L := Nat.mod_lt _ (by omega)
  refine ⟨n / L, ⟨by omega⟩, ?_, hL, Nat.mul_div_le n L, ?_, ?_⟩
  · change 3 ≤ n / L
    omega
  · change n - L * (n / L) < L
    omega
  · change n - L * (n / L) ≤ n / L
    omega

end SigmaModel.ChainEnd
