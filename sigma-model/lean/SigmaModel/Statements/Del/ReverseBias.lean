module

public import SigmaModel.Statements.Del.Reverse
public import SigmaModel.Statements.Del.ReverseDensity

/-!
# u.del.historyBias, u.del.residualBias (P2:L3810–3846)
Use the restricted joint densities from DelReverseDensity. The two biases
are controlled separately; the common history exponent precedes all accuracies.

The statement is split into three pieces with one common frame of constants and
hypotheses (`DelReverseBiasFrame`): the decomposition of the bias into the history
part and the residual part, and one estimate for each part. Each part is read for
the density at V and for the density at V' which the transport identity gives.
The assembly is in ReverseBiasAssembly.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory
open scoped ENNReal ContDiff

noncomputable section

section Densities

variable {g : Grid} [LinearOrder g.TestLabel]

/-- The density h₀ of P2:L3796, relative to the joint law at V. -/
def DelSourceDensity (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (z : Config g.X 3 × p.Collection) : ℝ :=
  DelJointCut p F S χ v z / ∫ y, DelJointCut p F S χ v y ∂DelJointDraw D p V

/-- The density h₁ of P2:L3800–3805, relative to the joint law at V'. The mass in
the denominator is the one at V. -/
def DelTargetDensity (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V V' : Config g.Y 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (T : Config g.X 3 ≃ Config g.X 3) (a₀ : ℝ)
    (z : Config g.X 3 × p.Collection) : ℝ :=
  DelJointCut p F S χ v (T.symm z.1,z.2) *
      Real.exp (a₀ + D.b * DelTransportIncrement D p V V' T (T.symm z.1,z.2)) /
    ∫ y, DelJointCut p F S χ v y ∂DelJointDraw D p V

/-- The covariance under the history law of the density and the test (P2:L3810–3830),
at a fixed residual field. -/
def DelHistoryBias (p : StepData g.X g.Y g.Y g.TestLabel 3) (f : Config g.X 3 → ℂ)
    (h : Config g.X 3 × p.Collection → ℝ) (V : Config g.Y 3) (q : Config g.X 3) : ℂ :=
  (∫ γ, (h (q,γ) : ℂ) * f (Collection.undo γ (q,V)).1 ∂p.π ∅ (q,V)) -
    ((∫ γ, h (q,γ) ∂p.π ∅ (q,V) : ℝ) : ℂ) * historyMean p f (q,V)

/-- The integrand of the covariance under the residual law of the two history means
(P2:L3832–3846). -/
def DelResidualBias (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (f : Config g.X 3 → ℂ)
    (h : Config g.X 3 × p.Collection → ℝ) (V : Config g.Y 3) (q : Config g.X 3) : ℂ :=
  ((∫ γ, h (q,γ) ∂p.π ∅ (q,V) : ℝ) : ℂ) *
    (historyMean p f (q,V) - projectedTest D p f V)

end Densities

/-- What is said about one restricted pair: the arguments are the data of the step,
the rates u and c of the cost, the exponent eps, the constant C, the transport with
its sets and width, the two coarse fields, the centre of the weights and the test. -/
abbrev DelBiasClaim :=
  ∀ (g : Grid) [LinearOrder g.TestLabel]
    (_D : ConditionalData g 2) (_p : StepData g.X g.Y g.Y g.TestLabel 3)
    (_Sstar : Config g.Y 3 → Config g.X 3) (_u _cDel _eps _C : ℝ)
    (_F : Finset g.Y) (_v : ℝ) (_χ : PassProfile (1/2) 1)
    (_T : Config g.X 3 ≃ Config g.X 3) (_a₀ : ℝ)
    (_V _V' : Config g.Y 3) (_o : g.Y) (_f : Config g.X 3 → ℂ), Prop

/-- The order of constants and the hypotheses of p.del.reverse on the two biases. -/
def DelReverseBiasFrame (claim : DelBiasClaim) : Prop :=
  ∀ (L : ℕ), 10 ≤ L →
    ∀ tests : Tests, tests.Valid →
    ∀ (c B a csp M' power Cc ac Ch ch vh Cmove cDrop cPath αHist Ctail ctail atail : ℝ)
      (M Ader : ℕ → ℝ) (j s₀ Pmove : ℕ),
      0 < c → 0 < B → 0 < a → 0 < csp → 0 < ac → 0 < ch → 0 < vh →
      1 ≤ Cmove → 0 < cDrop → 0 < cPath → 0 < αHist →
      0 < Ctail → 0 < ctail → 0 < atail →
    ∃ u₀ c₀ : ℝ, 0 < u₀ ∧ 0 < c₀ ∧
    ∀ u cDel : ℝ, 0 < u → u ≤ u₀ → 0 < cDel → cDel ≤ c₀ →
    ∀ χ : PassProfile (1/2) 1,
    ∀ eps v : ℝ, 0 < eps → eps < 1 → 0 < v →
    ∀ radius : ℕ, ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ g : Grid, g.L = L → ∀ [LinearOrder g.TestLabel],
    ∀ (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
      (θ : ℝ) (alloc : Allocation g),
      D.tests = tests → D.b = p.b → H₀ ≤ D.b →
      CutoffGuards (R := g.fine) (n := 3) tests →
      CutoffGuards (R := g.coarse) (n := 3) tests →
      D.Input c B a csp M' power Cc ac Ch ch vh M Ader j →
      p.Z ∅ = D.Z → RuleProperties p Cmove Pmove cDrop cPath →
      RuleSmooth p Cmove Pmove → Incoming p Cmove Pmove αHist s₀ →
      ObservationStep g p D.φ tests D.incoming.U D.centres θ alloc →
      alloc.Bounds → 1/2 ≤ θ → θ ≤ 2 →
    ∀ Sstar, CompactCentreEstimates g D.φ D.incoming D.b tests.τ tests.kpen
      tests.δ tests.σ Cc ac Ader j Sstar D.centres →
    DelResidualControl D Sstar Ctail ctail atail →
    ∀ (o : g.Y) (A P₀ F : Finset g.Y), o ∈ A → A ⊆ P₀ → P₀ ⊆ F →
      F ⊆ ball o radius → neighbourhood P₀ s₀ ⊆ F →
    ∀ V V', Ecut tests.rate V < 8*tests.T → Ecut tests.rate V' < 8*tests.T →
      agreesOff A V V' →
    ∀ (T : Config g.X 3 ≃ Config g.X 3) (a₀ : ℝ),
      DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀ →
      let ψ₀ := DelJointCut p F (Sstar V) χ v
      let ψ₁ := fun z : Config g.X 3 × p.Collection => ψ₀ (T.symm z.1,z.2)
      let Z₀ := ∫ z, ψ₀ z ∂DelJointDraw D p V
      let Z₁ := ∫ z, ψ₁ z ∂DelJointDraw D p V'
      1/2 ≤ Z₀ → 1/2 ≤ Z₁ →
      ∀ f : Config g.X 3 → ℂ, Measurable f → boundedTest f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart tests.τ)) →
        claim g D p Sstar u cDel eps C F v χ T a₀ V V' o f

/-- P2:L3810, L3832: the bias of the restricted draw, at V and after transport at V',
is the integral of the history covariance plus the residual covariance. -/
def DelReverseDecomposition.Stmt : Prop :=
  DelReverseBiasFrame fun g _ D p Sstar _ _ _ _ F v χ T a₀ V V' _ f =>
    let ψ₀ := DelJointCut p F (Sstar V) χ v
    let Z₀ := ∫ z, ψ₀ z ∂DelJointDraw D p V
    let ν₀ := (DelJointDraw D p V).withDensity (fun z => ENNReal.ofReal (ψ₀ z/Z₀))
    let ν₁ := ν₀.map (fun z => (T z.1,z.2))
    let h₀ := DelSourceDensity D p V F (Sstar V) χ v
    let h₁ := DelTargetDensity D p V V' F (Sstar V) χ v T a₀
    (∫ z, f (Collection.undo z.2 (z.1,V)).1 ∂ν₀) - projectedTest D p f V =
        (∫ q, DelHistoryBias (g := g) p f h₀ V q ∂compactResidual D V) +
          ∫ q, DelResidualBias D p f h₀ V q ∂compactResidual D V ∧
    (∫ z, f (Collection.undo z.2 (z.1,V')).1 ∂ν₁) - projectedTest D p f V' =
        (∫ q, DelHistoryBias (g := g) p f h₁ V' q ∂compactResidual D V') +
          ∫ q, DelResidualBias D p f h₁ V' q ∂compactResidual D V'

/-- u.del.historyBias, P2:L3810–3830. -/
def DelReverseHistoryBias.Stmt : Prop :=
  DelReverseBiasFrame fun g _ D p Sstar u cDel eps C F v χ T a₀ V V' o f =>
    let h₀ := DelSourceDensity D p V F (Sstar V) χ v
    let h₁ := DelTargetDensity D p V V' F (Sstar V) χ v T a₀
    ‖∫ q, DelHistoryBias (g := g) p f h₀ V q ∂compactResidual D V‖^2 ≤
        C*Real.exp (eps*D.b)*DelReverseCost D p u cDel f o V ∧
    ‖∫ q, DelHistoryBias (g := g) p f h₁ V' q ∂compactResidual D V'‖^2 ≤
        C*Real.exp (eps*D.b)*DelReverseCost D p u cDel f o V'

/-- u.del.residualBias, P2:L3832–3846. -/
def DelReverseResidualBias.Stmt : Prop :=
  DelReverseBiasFrame fun _ _ D p Sstar u cDel eps C F v χ T a₀ V V' o f =>
    let h₀ := DelSourceDensity D p V F (Sstar V) χ v
    let h₁ := DelTargetDensity D p V V' F (Sstar V) χ v T a₀
    ‖∫ q, DelResidualBias D p f h₀ V q ∂compactResidual D V‖^2 ≤
        C*Real.exp (eps*D.b)*DelReverseCost D p u cDel f o V ∧
    ‖∫ q, DelResidualBias D p f h₁ V' q ∂compactResidual D V'‖^2 ≤
        C*Real.exp (eps*D.b)*DelReverseCost D p u cDel f o V'

def DelReverseBias.Stmt : Prop :=
  DelReverseBiasFrame fun _ _ D p Sstar u cDel eps C F v χ T _ V V' o f =>
    let ψ₀ := DelJointCut p F (Sstar V) χ v
    let Z₀ := ∫ z, ψ₀ z ∂DelJointDraw D p V
    let ν₀ := (DelJointDraw D p V).withDensity (fun z => ENNReal.ofReal (ψ₀ z/Z₀))
    let ν₁ := ν₀.map (fun z => (T z.1,z.2))
    ‖(∫ z, f (Collection.undo z.2 (z.1,V)).1 ∂ν₀) - projectedTest D p f V‖^2 ≤
        C*Real.exp (eps*D.b)*DelReverseCost D p u cDel f o V ∧
    ‖(∫ z, f (Collection.undo z.2 (z.1,V')).1 ∂ν₁) - projectedTest D p f V'‖^2 ≤
        C*Real.exp (eps*D.b)*DelReverseCost D p u cDel f o V'

end
end SigmaModel
