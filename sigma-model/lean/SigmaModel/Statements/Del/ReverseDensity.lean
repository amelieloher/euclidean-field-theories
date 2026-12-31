module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Statements.Del.Residual

/-!
# u.del.reverseDensity (P2:L3776–3808)
Restricted density equality, before dividing by its positive mass.
The equality is a measure identity even when retained factors vanish.
-/

@[expose] public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {g : Grid} [LinearOrder g.TestLabel]

def DelJointDraw (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3) :
    Measure (Config g.X 3 × p.Collection) :=
  (compactResidual D V).bind fun q => (p.π ∅ (q,V)).map (fun γ => (q,γ))

def DelJointCut (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (z : Config g.X 3 × p.Collection) : ℝ := by
  classical
  exact if ∀ a ∈ memberList z.2, Disjoint a.sites F then
    ∏ x ∈ Finset.univ.filter (fun x => g.index x ∈ F),
      χ.f (dist (z.1 x) (S x)/v)
  else 0

/-- The increment uses the restored input, and only the unpenalized noise energy.
The affected residual penalty and wall terms are flat on the restriction. -/
def DelTransportIncrement (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (V V' : Config g.Y 3) (T : Config g.X 3 ≃ Config g.X 3)
    (z : Config g.X 3 × p.Collection) : ℝ := by
  classical
  let X := (Collection.undo z.2 (z.1,V)).1
  exact if X ∈ chart D.tests.τ ∧ T X ∈ chart D.tests.τ then
    D.incoming.U (T X) - D.incoming.U X +
      g.Wzero D.φ (T z.1) V' - g.Wzero D.φ z.1 V
  else 0

def DelRestrictedTransport (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (Sstar : Config g.Y 3 → Config g.X 3)
    (V V' : Config g.Y 3) (P₀ F : Finset g.Y) (eps v : ℝ)
    (χ : PassProfile (1/2) 1) (T : Config g.X 3 ≃ Config g.X 3)
    (a : ℝ) : Prop :=
  let move := fun z : Config g.X 3 × p.Collection => (T z.1,z.2)
  let unmove := fun z : Config g.X 3 × p.Collection => (T.symm z.1,z.2)
  let ψ₀ := DelJointCut p F (Sstar V) χ v
  let ψ₁ := ψ₀ ∘ unmove
  let inc := DelTransportIncrement D p V V' T
  Measurable T ∧ Measurable T.symm ∧ Measurable ψ₀ ∧ Measurable inc ∧
  (∀ x, if g.index x ∈ P₀ then
      ∃ O : Amb 3 ≃ₗᵢ[ℝ] Amb 3, O (Sstar V x : Amb 3) = (Sstar V' x : Amb 3) ∧
        ‖O.toContinuousLinearEquiv.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (Amb 3)‖ = dist (Sstar V x) (Sstar V' x) ∧
        ∀ q, T q x = rotSpin O (q x)
    else ∀ q, T q x = q x) ∧
  (∀ᵐ z ∂(DelJointDraw D p V).withDensity (fun z => ENNReal.ofReal (ψ₀ z)),
    (Collection.undo z.2 (T z.1,V')).1 = T (Collection.undo z.2 (z.1,V)).1) ∧
  ((DelJointDraw D p V).withDensity (fun z => ENNReal.ofReal (ψ₀ z))).map move =
    (DelJointDraw D p V').withDensity (fun z =>
      ENNReal.ofReal (ψ₁ z * Real.exp (a+D.b*inc (unmove z)))) ∧
  (∀ z z', 0 < ψ₀ z → 0 < ψ₀ z' →
    (z.1,V) ∈ p.output → (z'.1,V) ∈ p.output →
    p.active ∅ (z.1,V) z.2 → p.active ∅ (z'.1,V) z'.2 →
    |inc z-inc z'| ≤ eps/16)

/-- P2:L3776–3808. One family T of rotations, jointly measurable in the two coarse
fields and the fine field, serves all pairs. The increment bound e.clk.inc controls
the dependence of the energy increment on the exterior (P2:L3794); s₀ ≤ C₀ makes
the width at least the matching range. -/
def DelReverseDensity.Stmt : Prop :=
  ∀ (L : ℕ), 10 ≤ L →
    ∀ (tests : Tests), tests.Valid →
    ∀ (c B a csp M' power Cc ac Ch ch vh agr Cmove cDrop cPath αHist Ctail ctail atail : ℝ)
      (M Ader : ℕ → ℝ) (j s₀ Pmove : ℕ),
      0 < c → 0 < B → 0 < a → 0 < csp → 0 < ac → 0 < ch → 0 < vh → 0 < agr →
      1 ≤ Cmove → 0 < cDrop → 0 < cPath → 0 < αHist →
      0 < Ctail → 0 < ctail → 0 < atail →
    ∃ C₀ Ccut t₀ : ℝ, (s₀ : ℝ) ≤ C₀ ∧ 0 < C₀ ∧ 0 < Ccut ∧ 0 < t₀ ∧ t₀ < tests.τ/100 ∧
    ∀ χ : PassProfile (1/2) 1,
    ∀ eps acc : ℝ, 0 < eps → eps < 1 → 0 < acc → acc ≤ t₀ →
    ∀ radius : ℕ, ∃ C c₁ H₀ : ℝ, 0 < C ∧ 0 < c₁ ∧ 1 ≤ H₀ ∧
    ∀ g : Grid, g.L = L → ∀ [LinearOrder g.TestLabel],
    ∀ (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
      (θ : ℝ) (alloc : Allocation g),
      D.tests = tests → D.b = p.b → H₀ ≤ D.b →
      CutoffGuards (R := g.fine) (n := 3) tests →
      CutoffGuards (R := g.coarse) (n := 3) tests →
      D.Input c B a csp M' power Cc ac Ch ch vh M Ader j →
      IncrementMatch true tests.τ 1 agr s₀ D.incoming.U D.incoming.U →
      p.Z ∅ = D.Z → RuleProperties p Cmove Pmove cDrop cPath →
      RuleSmooth p Cmove Pmove → Incoming p Cmove Pmove αHist s₀ →
      ObservationStep g p D.φ tests D.incoming.U D.centres θ alloc →
      alloc.Bounds → 1/2 ≤ θ → θ ≤ 2 →
    ∀ Sstar, CompactCentreEstimates g D.φ D.incoming D.b tests.τ tests.kpen
      tests.δ tests.σ Cc ac Ader j Sstar D.centres →
    DelResidualControl D Sstar Ctail ctail atail →
    ∀ (o : g.Y) (A W : Finset g.Y), o ∈ A → A ∪ W ⊆ ball o radius →
      let w := Nat.ceil (C₀*(1+Real.log ((2+(A.card : ℝ))/(eps*acc))))
      let P₀ := neighbourhood A w
      let P₁ := neighbourhood A (2*w)
      let F := P₁ ∪ W
      let v := min (acc/2) (eps/(Ccut*P₁.card))
      ∃ T : Config g.Y 3 → Config g.Y 3 → (Config g.X 3 ≃ Config g.X 3),
        Measurable (fun z : (Config g.Y 3 × Config g.Y 3) × Config g.X 3 =>
          T z.1.1 z.1.2 z.2) ∧
        ∀ V V', Ecut tests.rate V < 8*tests.T → Ecut tests.rate V' < 8*tests.T →
          agreesOff A V V' →
          (∃ a : ℝ, DelRestrictedTransport D p Sstar V V' P₀ F eps v χ (T V V') a) ∧
          let ψ₀ := DelJointCut p F (Sstar V) χ v
          let ψ₁ := fun z : Config g.X 3 × p.Collection => ψ₀ ((T V V').symm z.1,z.2)
          let Z₀ := ∫ z, ψ₀ z ∂DelJointDraw D p V
          let Z₁ := ∫ z, ψ₁ z ∂DelJointDraw D p V'
          0 < Z₀ ∧ 0 < Z₁ ∧ min Z₀ Z₁ ≥ 1-C*Real.exp (-c₁*D.b) ∧
          (∀ z, 0 < ψ₀ z →
            ∀ x, g.index x ∈ W →
              dist (z.1 x) (Sstar V x) ≤ acc ∧ dist (T V V' z.1 x) (Sstar V' x) ≤ acc)

end
end SigmaModel
