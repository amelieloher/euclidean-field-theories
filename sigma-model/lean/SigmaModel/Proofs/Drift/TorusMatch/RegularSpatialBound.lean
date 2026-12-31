module

public import SigmaModel.Proofs.Drift.TorusMatch.WindowAssembly
public import SigmaModel.Proofs.Drift.TorusMatch.WindowDecay

/-!
# Exponentially small per-origin error of the cut cumulants, L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient FormalBoundsEstimates
open scoped Matrix

/-- A regular cut input with the common window and covariance gap
conditions has the prescribed per-origin exponential comparison. -/
theorem regular_cut_spatial_bound {sf s : ℕ} [NeZero sf] [NeZero s]
    {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε')
    (hTU : (Periods.square sf sf).IsCoarse g (Periods.square s s))
    (n D : ℕ) (a : PolyCoef) {q c B N R : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hR : 0 ≤ R) (havg : 2*g.side ≤ R)
    (htrace : 2*(R+2*(R+1)) < sf) (hshort : 2*((g.side+1)*R)+R < sf) (hQ : 2*R < s)
    (hSmall : O.SmallOn g Periods.plane Periods.plane c B)
    (herror : Real.exp (-(c/2)*R)*B*Fintype.card (Site sf sf) ≤
      (((√𝒞.c₀+B)*(4*Real.exp c)*((√𝒞.c₀+B)*(2*Real.exp c)) + B*B) *
        (1+Fintype.card (Site sf sf) : ℝ))⁻¹)
    (y : Lattice) (e : Amb n) (he : ‖e‖ = 1) (v : Site s s → Amb n)
    (hv : ∀ z, inner ℝ e (v z) = 0) (hV : ∀ z, ‖v z‖ ≤ 1)
    (j : ℕ) (hj : j ≤ 5) (E : ℝ)
    (hdecay :
      let ρ := min (q/8) (c/4)
      let C := (Fintype.card (planeBall (g.mat *ᵥ y) ((g.side+1)*R)) : ℝ)
      let M₁ := wickConstant n (2*D) B * (1+C)^(2*D)
      let M₂ := wickConstant n ((2*D)*2) B * (1+C)^((2*D)*2)
      2*(wickConstant n D B * N + 6 * WindowTail.connectedConstant n D D B * N^2 *
        DriftHighPrediction.latticeExpSum ρ)*Real.exp (-ρ*R) +
      Real.exp (-(q/2)*R)*N * (M₁+6*(planeBall y R).card*N*(M₂+M₁^2)) ≤ E) :
    let T := Periods.square sf sf
    let U := Periods.square s s
    let O' := cutOps g Periods.plane Periods.plane O R
    let a' := cutPoly a R
    let I : FormalInput Lattice Lattice :=
      ⟨n,g,Periods.plane,Periods.plane,O',𝒞.c₀,sym,a'⟩
    let J := formalInput n 𝒞.c₀ sym g O' a' T U
    WindowTail.TailBounds I D q c B N → WindowTail.TailBounds J D q c B N →
      |(I.lowCoef j y).eval (legValue e (v ∘ U.proj) 0) -
        (J.lowCoef j (U.proj y)).eval (legValue e v 0)| ≤ E := by
  dsimp only
  intro hI hJ
  have hd := regular_cut_window_data h hTU n D a hc hB hR havg htrace hSmall herror hI hJ
  exact (WindowMatchData.low_coef_bound hd y hR hR hshort hQ e he v hv hV j hj).trans hdecay

end SigmaModel.DriftTorusMatch
