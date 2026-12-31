module

public import SigmaModel.Proofs.Drift.TorusMatch.LowCoefCompare
public import SigmaModel.Proofs.Drift.TorusMatch.CutPositivity
public import SigmaModel.Proofs.Drift.TorusMatch.TailData
import all SigmaModel.Proofs.Drift.TorusMatch.Trace
import all SigmaModel.Proofs.Drift.TorusMatch.Truncation

/-!
# The common-carrier data of the cut regular step, L2238–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient FormalBoundsEstimates

/-- Instantiate the abstract window comparison for the cut plane input
and the cut, periodized input of a regular step. -/
theorem regular_cut_window_data {sf s : ℕ} [NeZero sf] [NeZero s]
    {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε')
    (hTU : (Periods.square sf sf).IsCoarse g (Periods.square s s))
    (n D : ℕ) (a : PolyCoef) {q c B N R : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hR : 0 ≤ R) (havg : 2*g.side ≤ R)
    (hshort : 2*(R+2*(R+1)) < sf)
    (hSmall : O.SmallOn g Periods.plane Periods.plane c B)
    (herror : Real.exp (-(c/2)*R)*B*Fintype.card (Site sf sf) ≤
      (((√𝒞.c₀+B)*(4*Real.exp c)*((√𝒞.c₀+B)*(2*Real.exp c)) + B*B) *
        (1+Fintype.card (Site sf sf) : ℝ))⁻¹) :
    let T := Periods.square sf sf
    let U := Periods.square s s
    let P := fineSites T U h.regular.grid.lawful hTU
    let Q := coarseSites U
    let O' := cutOps g Periods.plane Periods.plane O R
    let a' := cutPoly a R
    let I : FormalInput Lattice Lattice :=
      ⟨n,g,Periods.plane,Periods.plane,O',𝒞.c₀,sym,a'⟩
    let J := formalInput n 𝒞.c₀ sym g O' a' T U
    WindowTail.TailBounds I D q c B N → WindowTail.TailBounds J D q c B N →
      WindowMatchData P Q I J n D q c B N R := by
  dsimp only
  intro hI hJ
  let T := Periods.square sf sf
  let U := Periods.square s s
  let P := fineSites T U h.regular.grid.lawful hTU
  let Q := coarseSites U
  let O' := cutOps g Periods.plane Periods.plane O R
  let a' := cutPoly a R
  let I : FormalInput Lattice Lattice :=
    ⟨n,g,Periods.plane,Periods.plane,O',𝒞.c₀,sym,a'⟩
  let J := formalInput n 𝒞.c₀ sym g O' a' T U
  have hInv := regular_foldInvariant h.valid h.regular T U hTU
  have hInv' := cutOps_invariant h.regular.grid.lawful T U hTU hInv R
  have hFold := input_fold_data g h.regular.grid.lawful O' n 𝒞.c₀ sym a' T U hTU hInv'
    hc.le (cutOps_small hSmall R)
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hI,hJ,hFold.cov,?_,?_,?_⟩
  · exact KernelRange.cut O.cov R
  · exact cut_covariance_psd h T U hTU hc hB hSmall herror
  · intro φ he ht y j hj
    exact cut_term_eval g h.regular.grid O h.regular.step.2.2.1 n 𝒞.c₀ sym a
      U hTU hc.le hR havg hshort hInv hSmall φ he ht y j hj

end SigmaModel.DriftTorusMatch
