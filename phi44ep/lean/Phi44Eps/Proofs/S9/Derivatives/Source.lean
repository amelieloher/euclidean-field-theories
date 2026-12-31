module

public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Derivatives.Setup

/-!
# Proposition 9.3, derivatives at an arbitrary source

Paper `paper/phi44eps.tex`, lines 2801–2825.
-/

public section

open Filter

namespace Phi44Eps.Proofs

open Derivatives

/-- **Proposition 9.3, Derivatives at an arbitrary source** (`p.src.local`, line 2801). -/
theorem derivativesAtSource : Phi44Eps.DerivativesAtSource.Stmt := by
  filter_upwards [exists_weakData] with Cw ⟨c, hc, C, Cnk, h⟩
  have key (l : ℕ) : ∃ K c' : ℝ, 0 < c' ∧ (2 ≤ l → ∀ {ε : ℝ} {g : ENNReal} {lam R : ℝ}, Decaying c C ε g lam R →
      ∀ h, IsSource h → ∀ (x : Fin l → Space) (q : Fin l → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
        |logZDeriv (cutLaw ε g lam R h) q| ≤ K * Real.exp (-(c' * configDiam x / R))) := by
    by_cases hl : 2 ≤ l
    · obtain ⟨K, c', -, hc', h1⟩ := exists_diam_decay hc C l hl
      exact ⟨K, c', hc', fun _ => h1⟩
    · exact ⟨0, 1, one_pos, fun h => absurd h hl⟩
  choose Cl cl hcl hbound using key
  refine ⟨27 * C * (2 + c⁻¹), Cl, cl, hcl, h.mono fun K _ ⟨εstar, hε, h1⟩ => ⟨εstar, hε, fun ε hε0 hε1 g lam hg R hR hw h hh => ?_⟩⟩
  have H := (h1 ε hε0 hε1 g lam hg R hR hw).toDecaying
  refine ⟨(H.facts hh).1, fun x q hq => ?_, fun l hl x q hq => hbound l hl H h hh x q hq⟩
  rw [← H.integral_pairing hh (probe_finite hq)]
  exact H.mean_bound hc hh hq

end Phi44Eps.Proofs
