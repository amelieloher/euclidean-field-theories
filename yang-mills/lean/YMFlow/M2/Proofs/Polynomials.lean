module

public import YMFlow.M2.Proofs.Polynomials.S2Main

/-!
# Lemma 9.5 (l.polynomials)

`proof`: the expansion `PartPoly` (`Polynomials/S2Main.lean`), the covariance bound `PartCov`
(`Polynomials/CovMain.lean`) and the last claim `PartOne` (`Polynomials/One.lean`, from x.jensen).

The expansion follows 09:258-291:
* Step 1, (e.halfway) by induction on `n` (`HalfMain.halfway`): (e.onerecursion) from l.hsequation (`OneRec`), its
  premises for a local polynomial from x.polybridge `FeLoc` (`FePoly`), the polynomials `𝓜_{Y_i} f` (x.polybridge
  `LocMG`, `HalfDef.exists_Q`), (e.rvertex) (`HalfData`), the identity of the induction step (`Halfway`);
* Step 2 (`S2Step`): (e.onerecursion) for `G = 𝓜_𝓡 f` with `w = u`; its premises (`S2Flow.prem_G`) from the bound of
  every `F_e(G)` (`S2Fe`: the derivative of the bracket under the integrals by x.gaussequation PartInterp,
  Cauchy-Schwarz with the Gaussian `L²` norms of the polynomial factors and of the derivatives of `𝓡`, the latter by
  l.gaussaverage PartT or by (e.everyfield)), summed near and far from `𝒴` (`S2Prem`, `S2Ana`); `M1 InterpHyp` of `G`
  (`S2Interp`); `|𝓜_𝓡 G| ≤ Cβ^{-2u+ε}` (`S2RV`);
* the small `β` (`C₀ ≤ β < A₀(n, p, ε)`, the floor of the statement is fixed before `n, p, ε`): crude bounds uniform in
  the data (`S2Small`: the formal averages by x.polybridge `Bridge` and `Loc`).
The hypothesis l.smallfine is not used.
-/

public section

namespace YMFlow.M2.Proofs.Polynomials

/-- **Lemma 9.5 (l.polynomials).** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.HSEquation.Stmt N ε K) → (_root_.YMFlow.M2.GaussEquation.Stmt N ε K) →
    (_root_.YMFlow.M2.GaussAverage.Stmt N ε K) → (_root_.YMFlow.M2.Remainder.Stmt N ε K) →
    (_root_.YMFlow.M2.JensenP.Stmt N ε K) → (_root_.YMFlow.M2.PolyBridge.Stmt N) →
    (_root_.YMFlow.M2.NormEquiv.Stmt N) → (_root_.YMFlow.M2.Vertices.Stmt N ε K) →
    (_root_.YMFlow.SmallFine.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    _root_.YMFlow.M2.Polynomials.Stmt N ε K :=
  fun _ _ _ hHS hGE hGA hR hJ hPB hNE hV _ hFl =>
    ⟨partPoly hHS hGE hGA hR hJ hPB hNE hV hFl, partCov hGE hPB hNE hGA hR hFl, partOne hJ⟩

end YMFlow.M2.Proofs.Polynomials
