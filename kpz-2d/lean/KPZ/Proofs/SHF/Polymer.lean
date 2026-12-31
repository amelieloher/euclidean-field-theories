module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Proofs.SHF.Polymer.FixedGaps

/-!
# The continuum polymer (SHF paper, Section 7.1–7.2): proofs

* `KPZ.SHF.fixedGaps : FixedGaps.Stmt` — Lemma 7.1 (`paper-shf/sections/07-polymer.tex:35-45`),
  proved unconditionally; the joint version over several gaps and any smoothing time `b > 0` is
  `KPZ.SHF.PolymerProof.fddTendsto_gapIntegral`.
* `PolymerExists.Stmt` is not proved in this file.

Layout (`Polymer/`): `ProductTests` (Stone–Weierstrass for sums of product tests),
`ProductLaw` (convergence in law of products of pieces of flows against compactly supported
tests), `PiLintegral` (Fubini in `[0, ∞]` over `Fin n`, products of densities), `Chain` (the
chain of heat kernels), `PiecesMean` (the mean of a product of mollified pieces on disjoint time
intervals), `GapIntegrand` (the integrand of (e.flow.gaps) and its truncation), `FixedGaps` (the
assembly: Billingsley's Theorem 3.2 and Fatou under convergence in law).
-/
