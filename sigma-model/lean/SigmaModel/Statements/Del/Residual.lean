module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Statements.Stiff.Disk

/-!
# u.del.minimum, u.del.concentration
P2:L3766–3774, L3842–3845 and P2:L2784–2798.
The wall-limit and minimum comparison estimates are transferred to the
actual spin law, at the regular minimum and in the enlarged domain.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory
open scoped ENNReal ContDiff

def DelResidualControl {g : Grid} [LinearOrder g.TestLabel] (D : ConditionalData g 2)
    (Sstar : Config g.Y 3 → Config g.X 3) (C c rate : ℝ) : Prop :=
  (∀ x, ContinuousOn (fun V => Sstar V x) (chart (8*D.tests.τ))) ∧
  (∀ V V', Ecut D.tests.rate V < 8*D.tests.T → Ecut D.tests.rate V' < 8*D.tests.T →
      ∀ A : Finset g.Y, A.Nonempty →
      (∀ Y ∉ A, V Y = V' Y) →
      ∀ x, dist (Sstar V x) (Sstar V' x) ≤
        C * Real.exp (-rate*Hist.setDistance {g.index x} A)) ∧
  ∀ V, Ecut D.tests.rate V < 8*D.tests.T →
    let μ := compactResidual D V
    IsProbabilityMeasure μ ∧
    (∀ x u, 0 ≤ u → μ {q | u < dist (q x) (Sstar V x)} ≤
      ENNReal.ofReal (C*Real.exp (-c*D.b*u^2))) ∧
    ∀ f h : Config g.X 3 → ℂ, Measurable f → Measurable h →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      ContDiffOn ℝ ∞ (normalizedExtension h) (ambientChart (chart D.tests.τ)) →
      D.b * ‖histCov μ h f‖ ≤
        C*∑ x, ∑ y, Real.exp (-rate*siteDist (g.index x) (g.index y)) *
          Real.sqrt (∫ q, complexSiteSq h q x ∂μ) *
          Real.sqrt (∫ q, complexSiteSq f q y ∂μ)

/-- The small conditional radii and the flat-centre support precede the strength.
The constants M, M', power, Cc, ac come after L, as in ConditionalInverse and in
CompactStiffness: they may grow with L. The history rate vh and the increment rate
agr are fixed before L. The continuity of the minimum in the control is that of
CompactMinimum, and is used for the joint measurability of the paired draws.
P2:L1029–1053, L2540–2550, L2784–2798, L3771–3774. -/
def DelResidualBridge.Stmt : Prop :=
  ∀ φ, IsBump φ → ∀ c B a csp vh agr : ℝ,
    0 < c → 0 < B → 0 < a → 0 < csp → 0 < vh → 0 < agr →
    ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
    ∀ (M : ℕ → ℝ) (M' power Cc ac : ℝ),
      (∀ m, 0 < M m) → 0 < M' → 0 < power → 0 < Cc → 0 < ac →
    ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
    ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
    ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2)
      (j s₀ : ℕ) (Ader : ℕ → ℝ) (Ch ch : ℝ), 0 < Ch → 0 < ch →
    ∃ Ctail ctail rate H₀ : ℝ, 0 < Ctail ∧ 0 < ctail ∧ 0 < rate ∧ 1 ≤ H₀ ∧
    ∀ (g : Grid) [LinearOrder g.TestLabel], g.L = L →
    ∀ (D : ConditionalData g 2),
      D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
      HEq D.penCut penCut → D.wallCut = wallCut → H₀ ≤ D.b →
      D.Input c B a csp M' power Cc ac Ch ch vh M Ader j →
      CutoffGuards (R := g.fine) (n := 3) tests →
      CutoffGuards (R := g.coarse) (n := 3) tests →
      IncrementMatch true tests.τ 1 agr s₀ D.incoming.U D.incoming.U →
      (∀ V ∈ chart tests.τ, ∀ q : Config g.X 3,
        (∀ x, residualChord q (D.centres V) x ≤ 2*tests.σ) →
          q ∈ chart (tests.τ/4)) →
    ∀ Sstar, CompactCentreEstimates g φ D.incoming D.b tests.τ tests.kpen
      tests.δ tests.σ Cc ac Ader j Sstar D.centres →
      DelResidualControl D Sstar Ctail ctail rate

/-- Actual conditional data on the same chain, with all constants fixed
before H. The witnesses are the ones supplied by the conditional construction. -/
def DelThreeControls {L : ℕ} (r : Rules 3 L) {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs) : Prop :=
  ∀ i : Fin (r.schedule H β R).J,
    let g := (r.schedule H β R).grid hs false i
    letI := (D.steps false i).order
    ∃ W : ConditionalData g 2,
      W.φ = r.φ ∧ W.tests = r.t ∧ W.b = D.b i.val ∧
      W.incoming = D.incoming false i ∧ W.centres = (D.laws false).centres i ∧
      W.Z = (D.laws false).Zstep i ∧
      W.Input r.c r.B r.aPred r.csp r.M' r.power r.Cc r.ac r.Ch r.ch r.vh r.M r.Ader r.j ∧
      ∃ Sstar, CompactCentreEstimates g r.φ W.incoming W.b r.t.τ r.t.kpen
        r.t.δ r.t.σ r.Cc r.ac r.Ader r.j Sstar W.centres ∧
        DelResidualControl W Sstar r.Ctail r.ctail r.atail

end SigmaModel
