module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# x.hist.generator, x.hist.localtest (P2:L1982–2001, L2139)

Births and deletions on the common collection space. Inactive states and
inadmissible additions have zero rate. The centre inverse is specified by an
equation in the statements.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace SigmaModel.Hist

noncomputable section

open Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

def StepData.admits (E : Set d.Word) (r : State X Y n) (γ : d.Collection) (g : d.Word) :
    Prop :=
  d.active E r γ ∧ g.IsHistory d.cap ∧ g ∉ E ∧ 0 < d.localWeight g r ∧
    ∀ h ∈ memberList γ, g.compatible h

def StepData.rate (E : Set d.Word) (r : State X Y n) (γ : d.Collection) (g : d.Word) :
    ℝ := by
  classical
  exact if d.admits E r γ g then
    d.localWeight g r *
      Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ)
  else 0

def StepData.delta (E : Set d.Word) (r : State X Y n) (F : d.Collection → ℂ)
    (γ : d.Collection) (g : d.Word) : ℂ := by
  classical
  exact if d.admits E r γ g then F (Collection.insert γ g) - F γ else 0

def StepData.generator (E : Set d.Word) (r : State X Y n) (F : d.Collection → ℂ)
    (γ : d.Collection) : ℂ := by
  classical
  exact if d.active E r γ then
    (∑ j ∈ members γ, (F (Collection.erase γ j) - F γ)) +
    ∫ g, (d.rate E r γ g : ℂ) * d.delta E r F γ g
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap
  else 0

def StepData.form (E : Set d.Word) (r : State X Y n) (t : d.Word → ℝ)
    (F : d.Collection → ℂ) : ℝ :=
  ∫ γ, ∑ j ∈ members γ, match γ j with
    | Sum.inl _ => 0
    | Sum.inr g => t g * ‖F γ - F (Collection.erase γ j)‖ ^ 2
  ∂d.π E r

def spatialWeight (x : Site R R) (u : ℝ) (g : d.Word) : ℝ :=
  Real.exp (-u * g.sites.sup (siteDist x))

def coverWeight (A : Finset (Site R R)) (u : ℝ) (g : d.Word) : ℝ :=
  ∑ y ∈ g.sites, Real.exp (-u * setDistance {y} A)

def StepData.score (E : Set d.Word) (r : State X Y n) (z : X ⊕ Y) (v : Amb n)
    (γ : d.Collection) : ℝ := by
  classical
  exact if d.active E r γ then
    jointJet (fun r' => Real.log (d.weight E r' γ)) r ![z] ![v] else 0

def histCov {S : Type} [MeasurableSpace S] (μ : Measure S) (F G : S → ℂ) : ℂ :=
  ∫ x, conj (F x - ∫ y, F y ∂μ) * (G x - ∫ y, G y ∂μ) ∂μ

def boundedTest {S : Type} (F : S → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s, ‖F s‖ ≤ K

def localRestriction (A : Finset (Site R R)) (γ : d.Collection) : d.Collection :=
  fun j => match γ j with
    | Sum.inl u => Sum.inl u
    | Sum.inr g => if (g.sites ∩ A).Nonempty then Sum.inr g else Sum.inl ()

def localTest (A : Finset (Site R R)) (F : d.Collection → ℂ) : Prop :=
  Measurable F ∧ ∀ γ, F γ = F (localRestriction d A γ)

def StepData.moment (E : Set d.Word) (r : State X Y n) (x : Site R R) (p : ℝ) : ℝ :=
  ∫ γ, (∑ j ∈ members γ,
    match γ j with
    | Sum.inl _ => 0
    | Sum.inr g => if x ∈ g.sites then Real.exp (p * (g.1.count + setDiameter g.sites))
      else 0) ^ p ∂d.π E r

def StepData.inverseEquation (E : Set d.Word) (r : State X Y n)
    (F G : d.Collection → ℂ) : Prop :=
  Measurable G ∧ boundedTest G ∧ (∫ γ, G γ ∂d.π E r) = 0 ∧
    (∀ γ, d.active E r γ →
      -d.generator E r G γ = F γ - ∫ γ', F γ' ∂d.π E r) ∧
    ∀ γ, ¬d.active E r γ → G γ = 0


def StepData.birthScore (E : Set d.Word) (r : State X Y n) (z : X ⊕ Y)
    (v : Amb n) (γ : d.Collection) (g : d.Word) : ℝ := by
  classical
  exact if d.admits E r γ g then
    jointJet (fun r' => Real.log (d.rate E r' γ g)) r ![z] ![v] else 0

def complexJet {m : ℕ} (f : State X Y n → ℂ) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) : ℂ :=
  jet (f ∘ splitState) (joinState r) I v

end
end SigmaModel.Hist


