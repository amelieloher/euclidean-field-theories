module

public import SigmaModel.Defs.Stiff.Construction

/-!
# t.grad.scales, the construction: conditional data, P2:L2440–2463, L2481, L2800,
and the choice of constants with the two extensions, P2:L2345–2350, L2973–3032
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix ContDiff

namespace SigmaModel

noncomputable section

/-- The conditional data of every step of a chain satisfy `ConditionalData.Input`. The history
rate depends on α only, and the history constants on the rules only. Used inside the induction
(for the new step) and for the three deletion controls. Sources: `HistoryLogDecay`,
`HistoryLogAgreement`, `HistoryNormalisation`, `HistoryPartitionSmooth`, `HistoryRotation`. The
guard 8T < τ^p on the coarse side makes the output domain invariant under rotations, since the
centres are equivariant on chart(4τ) only; the chain exports it.
P2:L2440–2463, L2481, L2800. -/
def ChainConditional.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ α : ℝ, 0 < α → ∃ vh : ℝ, 0 < vh ∧
  ∀ (Cmove : ℝ) (Pmove : ℕ) (cDrop cPath : ℝ) (s₀ : ℕ),
    1 ≤ Cmove → 0 < cDrop → 0 < cPath →
  ∃ Ch ch b₀ : ℝ, 0 < Ch ∧ 0 < ch ∧ 1 ≤ b₀ ∧
  ∀ t : Tests, t.Valid →
  ∀ (g : Grid), g.Legal → ∀ [LinearOrder g.TestLabel],
  ∀ (p : Hist.StepData g.X g.Y g.Y g.TestLabel (d+1)) (I : Incoming g (d+1))
    (S : Config g.Y (d+1) → Config g.X (d+1)) (A : Allocation g) (θ : ℝ),
    b₀ ≤ p.b → (t.τ^2)⁻¹ ≤ p.b →
    Hist.RuleProperties p Cmove Pmove cDrop cPath → Hist.RuleSmooth p Cmove Pmove →
    Hist.Incoming p Cmove Pmove α s₀ → (∀ j, (p.rules j).RotationEquivariant) →
    Hist.ObservationStep g p φ t I.U S θ A →
    Hist.CutoffGuards (R := g.coarse) (n := d+1) t →
  ∀ (c B a csp M' pow Cc ac : ℝ) (M Ader : ℕ → ℝ) (j : ℕ), 0 < c →
    StepRegular t.τ csp p.b M M' pow I.U I.K → IsQuadratic c B csp I.K →
    (g.A φ I.K).transpose = g.A φ I.K →
    (∀ f, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic (g.A φ I.K) f) →
    (∀ x, ∑ y, |g.A φ I.K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) →
    g.A φ I.K * g.P φ I.K = (g.Q φ).transpose →
    g.PredictionBound φ I.K a B → (∀ x, ∑ Y, g.P φ I.K x Y = 1) →
    (∃ Sstar, CompactCentreEstimates g φ I p.b t.τ t.kpen t.δ t.σ Cc ac Ader j Sstar S) →
  ∃ W : ConditionalData g d,
    W.φ = φ ∧ W.tests = t ∧ W.b = p.b ∧ W.incoming = I ∧ W.centres = S ∧ W.Z = p.Z ∅ ∧
    W.Input c B a csp M' pow Cc ac Ch ch vh M Ader j

/-- The constants of t.grad.scales in the order of P2:L2345–2350, L2947–2971, with the two
properties `Extends` and `Finishes` of the resulting rules. The increment constant and ρ
precede `Cmin`, and CL may be taken above any bound, because the theorem uses one constant CL
also in the clock. -/
def CompactClockConstruction.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ : ℝ → ℝ, IsBump φ → ∀ a₂Min : ℝ,
  ∃ (F : FormClass) (c B aPred h cK csp η α A E ε : ℝ),
    0 < h ∧ h < F.rate/4 ∧ 0 < cK ∧ 0 < csp ∧ 0 < η ∧ 0 < α ∧
    8*csp < cK ∧ cK < h/4 ∧ α < cK/8 ∧ α < η/100 ∧ α ≤ csp/2 ∧ α ≤ 1/2 ∧
    0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < B ∧ 0 < aPred ∧ 0 < ε ∧
  ∃ L₀ : ℕ, 1000000 < L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L →
    8 ≤ L*min cK (min csp η) →
  ∃ (κ₀ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ),
    κ₀ 0 = laplaceForm ∧ (∀ i, IsForm F (κ₀ i)) ∧
    IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ ∧
  ∃ (T : ℕ → DriftSeries d Lattice) (e : ℕ → ℝ) (h₁ Cinc ρ : ℝ),
    0 < h₁ ∧ (∀ m, 0 < e m) ∧ 0 < Cinc ∧ 0 < ρ ∧ ρ < 1 ∧
  ∀ Cmin : ℝ,
  ∃ (M : ℕ → ℝ) (M' p CL Cc ac hNoise kpen ζ τ₀ : ℝ),
    (∀ m, 0 < M m) ∧ 0 < M' ∧ 0 < p ∧ 0 < CL ∧ Cmin ≤ CL ∧ 0 < Cc ∧ 0 < ac ∧
    0 < hNoise ∧ 0 < kpen ∧ 0 < ζ ∧ ζ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ Tmax : ℝ, 0 < Tmax →
  ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ τ/100 ∧
  ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
  ∀ (meshMin : ℝ → ℕ) (pathChord : ℝ → ℝ),
    (∀ a₂ > 8, 3*a₂ ≤ pathChord a₂) →
  ∃ (t₀ : Tests) (a₂ : ℝ) (cut : PassProfile 1 2) (S : ℝ),
    t₀.Valid ∧ t₀.τ = τ ∧ t₀.σ = σ ∧ t₀.h = hNoise ∧
    t₀.kpen = kpen ∧ t₀.ζ = ζ ∧ t₀.T ≤ Tmax ∧ 8 < a₂ ∧ a₂Min ≤ a₂ ∧
    meshMin a₂ ≤ t₀.mesh ∧ 0 < S ∧
    Real.sqrt t₀.δ ≤ τ^3 ∧ Real.sqrt (kpen*t₀.δ) ≤ σ/8 ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ t₀.δ →
    let t := {t₀ with δ := δ}
    ∃ (j s₀ radius : ℕ) (Ader : ℕ → ℝ),
      (∀ m, 0 < Ader m) ∧ L^2 ≤ s₀ ∧ 1000*(j+L+2) ≤ s₀ ∧
      (s₀ : ℝ) ≤ S*(1+|Real.log δ|) ∧
    ∃ (Cmove : ℝ) (Pmove : ℕ) (cDrop cPath : ℝ),
      1 ≤ Cmove ∧ 0 < cDrop ∧ 0 < cPath ∧
    ∀ a : ℝ, 0 < a → ∀ C₁ : ℝ,
      let r : ClockRules d :=
        { φ := φ, F := F, κ₀ := κ₀, h := h, CL := CL, csp := csp, η := η, α := α, A := A,
          E := E, cK := cK, M := M, M' := M', p := p, c := c, B := B, aPred := aPred,
          Cc := Cc, ac := ac, C₁ := C₁, cρ := 1, ρ := ρ, ε := ε, t := t, a₂ := a₂,
          a₃ := pathChord a₂, cut := cut, j := j, s₀ := s₀, radius := radius, Ader := Ader,
          Cmove := Cmove, Pmove := Pmove, cDrop := cDrop, cPath := cPath,
          L := L, a := a, h₁ := h₁, T := T, e := e }
      r.Extends Cinc ρ ∧ r.Finishes

end
end SigmaModel
