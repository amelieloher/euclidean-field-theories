module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Unique.Late
import Phi44Eps.Proofs.S10.Unique.Mean

/-!
# Proposition 10.1, Uniqueness: the functional and the two numbers

Paper `paper/phi44eps.tex`, `p.fix.unique`, line 3341, proof at lines 3514–3534. The statement is proved from (e.fix.decay) for critical laws (`CriticalLawDecay.Stmt`) and from Proposition 10.5 (`LawComparison.Stmt`).
-/

public section

open Filter

namespace Phi44Eps.Proofs

/-- **Proposition 10.1**, the functional and the numbers `y_*` and `g_*` (line 3341). -/
theorem fixedPointUniquenessFunctional_of (h1 : Phi44Eps.CriticalLawDecay.Stmt) (h2 : Phi44Eps.LawComparison.Stmt) : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt := by
  filter_upwards [FixedUnique.exists_good h1 h2] with Cw h
  refine h.mono fun K _ ⟨εstar, hε, h⟩ => ⟨εstar, hε, fun ε h0 hlt g lam S N hS => ?_⟩
  have H := (h ε h0 hlt).2.2.1 g lam S N hS
  exact ⟨H.law.mono fun _ hk => ⟨hk.pos, hk.chi, hk.exists_zero.1⟩, H.functional, H.mass, H.coupling⟩

end Phi44Eps.Proofs
