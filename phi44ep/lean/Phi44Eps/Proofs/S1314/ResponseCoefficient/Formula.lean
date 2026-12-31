module

public import Phi44Eps.Statements.S1314.GrowthRate
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Primes

/-!
# The response through the law at one length

Paper `paper/phi44eps.tex`, line 5056 (e.therm.explicit): the derivative of `χ_R` in the insertion is that of Proposition 7.1, summed over the sites.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open InsertionResponse

/-- **The response through the law at the length `R` alone** (e.therm.explicit, line 5056). -/
theorem responseFormula : Phi44Eps.ResponseFormula.Stmt := by
  intro ε hε g lam hgb r R hr hR hχ
  have hp : IsFlowParam ε g lam := ⟨hε.1, hε.2, hgb⟩
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have hX := (shapeSeries ε g lam R hp hR hχ).chi_pos
  obtain ⟨R₂, hR₂, s₁, hs₁, hw⟩ := exists_window hp hQ hR hχ
  have h1 := (hasSum_insertionDeriv hw hd hR hR₂.le ⟨le_rfl, hs₁.le⟩ le_rfl (isSlow_one 1) (Or.inl rfl)).2.1
  rw [insertedLaw_zero] at h1
  refine ⟨h1.congr fun t => one_mul _, ?_⟩
  have h2 : rLoop (cutLaw ε g lam R 0) 1 (flowKernel ε r) (wOne 1) = ∑' p : PinnedFamily Site 2 × Site × Site,
      flowKernel ε r (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2) := tsum_congr fun t => one_mul _
  rw [response, insertedChi_eq hp hQ hd hR hχ, (dSum_eq hp hQ hd hR hχ le_rfl).2 (isSlow_one 1),
    rPairs_one (converge_cut hp hR hχ).1 (flowKernel_nonneg' hp hr) (flowKernel_total ε r), ← cutChi_eq hp hR, h2]
  field_simp

end Phi44Eps.Proofs
