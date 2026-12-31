module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.SpecificHeat.MassRow
import Phi44Eps.Proofs.S1314.SpecificHeat.IsingMass.MassFormula
import Phi44Eps.Proofs.S1314.SpecificHeat.RowFinite
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S9.Covariance.LowOrder
import Phi44Eps.Proofs.S9.Transfer.LogZControl

/-!
# The derivative of `log Z_R` in the inverse temperature, along `w_R`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (line 5404): `∂_b log Z_R = b⁻¹ E_h[½⟨φ,Pφ⟩] + (2b)⁻¹ E_h[⟨h,φ⟩]`, `b = -λ`. This is the row that `exists_ising_error` compares with the energy.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

variable {ε lam R : ℝ} {k : Field}

theorem massRow_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hR : 1 ≤ R) (hχ : cutSusceptibility ε ⊤ lam R < ⊤) (hk : IsSource k) :
    massRow ε ⊤ lam R k = ∑' v, halfKernel R v *
      ((-lam)⁻¹ * ((1 / 2) * ∑' p : Site × Site, interactionKernel ε 0 (cutKernel ε R) (p.1 - p.2) * cov[fun φ => φ v, fun φ => φ p.1 * φ p.2; cutLaw ε ⊤ lam R k]) +
        (2 * -lam)⁻¹ * (fieldMean (cutLaw ε ⊤ lam R k) v + ∑' x, k x * fieldCov (cutLaw ε ⊤ lam R k) v x)) := by
  have hR0 : 0 < R := by linarith
  have hg : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  obtain ⟨-, hexp, -⟩ := arbitraryFieldLattice ε hε ⊤ lam (ENNReal.ofReal R) k hg (ENNReal.ofReal_pos.2 hR0) (.inr ⟨ENNReal.ofReal_lt_top, by rwa [chiTop_ofReal ε ⊤ lam hR0], hk.choose, 1, hk.choose_spec⟩)
  have e : cutLawTop ε ⊤ lam (ENNReal.ofReal R) k = cutLaw ε ⊤ lam R k := by simp [cutLawTop, cutLaw, cutKernelTop, ENNReal.toReal_ofReal hR0.le]
  rw [e] at hexp
  rw [massRow_eq]
  refine tsum_congr fun v => ?_
  congr 1
  have hq : ∀ i, ((![Pi.single v 1] : Fin 1 → Field) i).support.Finite := fun i => by fin_cases i; exact (Set.finite_singleton v).subset Pi.support_single_subset
  have h := (IsingMass.hasDerivAt_logZ_ising hε hlam hR hχ hk le_rfl hq).deriv
  have e1 (x : Site) : logZDeriv (cutLaw ε ⊤ lam R k) (Fin.snoc (α := fun _ => Field) ![Pi.single v 1] (Pi.single x 1)) = fieldCov (cutLaw ε ⊤ lam R k) v x := by
    rw [← SourceCov.logZDeriv_pair hexp v x]
    congr 1
    funext i
    fin_cases i <;> rfl
  have e2 : logZDeriv (cutLaw ε ⊤ lam R k) ![Pi.single v 1] = fieldMean (cutLaw ε ⊤ lam R k) v := by
    refine Eq.trans ?_ (Transfer.logZDeriv_single _ ![v])
    congr 1
    funext i
    fin_cases i
    rfl
  have e3 (p : Site × Site) : IsingMass.pairCum (cutLaw ε ⊤ lam R k) p.1 p.2 ![Pi.single v 1] = cov[fun φ => φ v, fun φ => φ p.1 * φ p.2; cutLaw ε ⊤ lam R k] := by
    rw [← IsingMass.pairMeanDeriv_eq, pairMeanDeriv_one hexp]
  rw [massJet]
  simp only [logZJet]
  rw [h, IsingMass.massSide]
  simp only [e1, e2, e3, Nat.cast_one, one_mul]
  ring

end Phi44Eps.Proofs.SpecificHeat
