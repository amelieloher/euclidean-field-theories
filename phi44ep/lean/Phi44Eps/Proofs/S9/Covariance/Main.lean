module

public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.S9.Covariance.Bounds
import Phi44Eps.Proofs.S9.Covariance.FirstTerm
import Phi44Eps.Proofs.S9.Derivatives.Local

/-!
# Proposition 9.6, the covariance at an arbitrary source

Paper `paper/phi44eps.tex`, lines 2894–2950.
-/

public section

open MeasureTheory Filter

namespace Phi44Eps.Proofs

open Derivatives SourceCov

/-- **Proposition 9.6, The covariance at an arbitrary source** (`p.src.cov`, `p.src.cov2`, line 2894). -/
theorem covarianceAtSource : Phi44Eps.CovarianceAtSource.Stmt := by
  filter_upwards [exists_weakData] with Cw ⟨c, hc, C, Cnk, h⟩
  choose Ck _ hbound using exists_bounds hc C Cnk
  refine ⟨Ck, h.mono fun K _ ⟨εstar, hε, h1⟩ => ⟨εstar, hε, fun ε hε0 hε1 g lam hg R hR hw h hh => ?_⟩⟩
  have H := h1 ε hε0 hε1 g lam hg R hR hw
  refine ⟨(H.toDecaying.facts hh).1, fun x => ?_⟩
  have e (y : Site) : twoPoint (cutLaw ε g lam R 0) (x - y) = pairMoment (cutLaw ε g lam R 0) x y := by
    rw [pairMoment_comm, H.toDecaying.pairMoment_eq]
  simp only [e]
  refine ⟨fun y => ?_, fun k => hbound k H h hh x⟩
  have h2 := (quad_facts H x (amplitudeFrom_nonneg H.pos fun _ => norm_nonneg _) (fun z => (abs_le_amplitudeFrom H.pos (fun _ => norm_nonneg _)
    (hh.bddAbove ε H.pos (siteToSpace x)) z).trans_eq (by rw [wt_eq]; rfl)) 0).1 y
  simpa only [mul_assoc] using h2

end Phi44Eps.Proofs
