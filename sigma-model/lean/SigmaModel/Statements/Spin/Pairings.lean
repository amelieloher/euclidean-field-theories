module

public import SigmaModel.Statements.Bg.Gauss2.Wick

/-!
# Weighted connected Gaussian pairings with an insertion

l.spin.contraction/ii (L3483–L3489), u.s89.cov-expansion (L3685–L3698),
e.spin.same (L3721–L3727). `Bg.WickConnected` supplies the connected expansion;
`Bg.Wick` supplies the absolute moments of each monomial. Deterministic legs,
including output coordinates and derivatives of the mean, may have zero covariance.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

noncomputable section

/-- A homogeneous scalar polynomial given by coefficients of ordered monomials. -/
def spinWickEval {I : Type} [Fintype I] {m : ℕ}
    (A : (Fin m → I) → ℝ) (z : I → ℝ) : ℝ :=
  ∑ v, A v * ∏ i, z (v i)

/-- Exponential coefficient sum about a test centre. -/
def spinWickAnchor {I : Type} [Fintype I] {m : ℕ}
    (d : I → I → ℝ) (η : ℝ) (o : I) (A : (Fin m → I) → ℝ) : ℝ :=
  ∑ v, |A v| * Real.exp (η * ∑ i, d o (v i))

/-- The insertion has bounded diameter-weighted total coefficients through any one coordinate. -/
def spinWickIncident {I : Type} [Fintype I] {m : ℕ}
    (d : I → I → ℝ) (η : ℝ) (o : I) (A : (Fin m → I) → ℝ) : ℝ :=
  open Classical in
  ∑ v ∈ Finset.univ.filter (fun v => ∃ i, v i = o),
    |A v| * Real.exp (η * ∑ i, d o (v i))

/-- Mean-centred covariance and its version with one mean-centred insertion. -/
def spinWickMoment {X : Type} [MeasurableSpace X] (μ : Measure X)
    (A B : X → ℝ) (D : Option (X → ℝ)) : ℝ :=
  ∫ z, (A z - ∫ x, A x ∂μ) * (B z - ∫ x, B x ∂μ) *
    (match D with | none => 1 | some f => f z - ∫ x, f x ∂μ) ∂μ

/-- L3489, L3693–L3698, L3727. The two-test estimates include decay between centres.
The mean size appears only raised to the appropriate total degree.
Inputs: `Bg.Wick`, `Bg.WickConnected`; expand each affine monomial about
the centred Gaussian. -/
def SpinConnectedPairings.Stmt : Prop :=
  ∀ (m₁ m₂ m₃ k : ℕ) (η K : ℝ), 0 < η → 0 < K →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → I → ℝ),
      (∀ i j, 0 ≤ d i j ∧ d i j = d j i) →
      (∀ i, d i i = 0) → (∀ i j k, d i k ≤ d i j + d j k) →
      ∀ (o o' : I) (P : Matrix I I ℝ) (m : I → ℝ) (A₀ : ℝ),
        P.PosSemidef → 1 ≤ A₀ →
        (∀ i, ∑ j, Real.exp (η * d i j) * |P i j| ≤ K) →
        (∀ i, |m i| ≤ A₀ * (1 + d o i) ^ k) →
        ∀ (A : (Fin m₁ → I) → ℝ) (B : (Fin m₂ → I) → ℝ)
          (D : (Fin m₃ → I) → ℝ) (M : ℝ),
        0 ≤ M → (∀ i, spinWickIncident d η i D ≤ M) →
        let μ := Bg.gaussianCoords m P
        let N₁ := spinWickAnchor d η o A
        let N₂ := spinWickAnchor d η o' B
        let decay := Real.exp (-c * d o o')
        let f := spinWickEval A
        let g := spinWickEval B
        let h := spinWickEval D
        |spinWickMoment μ f g none| ≤ C * N₁ * N₂ * A₀ ^ (m₁ + m₂) * decay ∧
        |spinWickMoment μ f g (some h)| ≤
          C * N₁ * N₂ * M * A₀ ^ (m₁ + m₂ + m₃) * decay ∧
        |spinWickMoment μ f h none| ≤ C * N₁ * M * A₀ ^ (m₁ + m₃)

end

end SigmaModel
