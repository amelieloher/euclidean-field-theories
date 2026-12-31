module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Unique.Joint
import Phi44Eps.Proofs.S10.Unique.Late
import Phi44Eps.Proofs.S10.Unique.Mean

/-!
# Proposition 10.1, Uniqueness: the derivatives converge

Paper `paper/phi44eps.tex`, line 3360.
-/

public section

open Filter

namespace Phi44Eps.Proofs

/-- **The derivatives converge** (line 3360), at every source in `C_c(ℝ³)`. -/
theorem fixedPointUniquenessDerivatives_of (h1 : Phi44Eps.CriticalLawDecay.Stmt) (h2 : Phi44Eps.LawComparison.Stmt) : Phi44Eps.FixedPointUniqueness.partDerivatives.Stmt := by
  filter_upwards [FixedUnique.exists_good h1 h2] with Cw h
  refine h.mono fun K _ ⟨εstar, hε, h⟩ => ⟨εstar, hε, fun ε h0 hlt g lam S N hS l _ p q hp hq => ?_⟩
  obtain ⟨-, -, h3, h4⟩ := h ε h0 hlt
  have H := h3 g lam S N hS
  exact ⟨H.law.mono fun _ hk => (hk.exists_law hp).1, H.tendsto_deriv (h4 1 one_pos) hp hq⟩

end Phi44Eps.Proofs
