module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Defs.Hist.Observation

/-!
# x.clk.clock, t.grad.scales, P2:L2947–3060
Both compact chains carry the same strength sequence. The reference kernel
is one plane lift per level; no plane kernel is selected by a definition.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred
open scoped Matrix ENNReal

namespace SigmaModel.Stiff

noncomputable section

structure MarkedStage (X Y B J : Type) [DecidableEq B] (n : ℕ) where
  order : LinearOrder J
  data : Hist.StepData X Y B J n

structure Chain (s : Schedule) (hs : s.Valid) where
  b : ℤ → ℝ
  laws : ∀ ref : Bool, LawData s hs ref
  K : ∀ ref : Bool, (i : Fin (s.J+1)) →
    Matrix (s.LevelSite ref i) (s.LevelSite ref i) ℝ
  κ : Fin (s.J+1) → Lattice → ℝ
  initial : ∀ ref : Bool,
    MarkedStage (s.LevelSite ref 0) Empty (s.LevelSite ref 0)
      (InitialLabel (s.sideAt ref 0)) s.n
  steps : ∀ (ref : Bool) (i : Fin s.J),
    MarkedStage (s.grid hs ref i).X (s.grid hs ref i).Y (s.grid hs ref i).Y
      (s.grid hs ref i).TestLabel s.n
  allocation : ∀ ref (i : Fin s.J), Allocation (s.grid hs ref i)
  terminal : ∀ ref : Bool,
    MarkedStage (s.LevelSite ref (Fin.last s.J)) Empty (s.LevelSite ref (Fin.last s.J))
      (Bond (s.sideAt ref (Fin.last s.J))) s.n

variable {s : Schedule} {hs : s.Valid}

def Chain.incoming (D : Chain s hs) (ref : Bool) (i : Fin s.J) :
    Incoming (s.grid hs ref i) s.n :=
  ⟨(D.laws ref).U i.castSucc, D.K ref i.castSucc⟩

def Chain.HistoryEquations (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests)
    (a₂ : ℝ) (cut : PassProfile 1 2) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) : Prop :=
  ∀ ref,
    (D.laws ref).Equations φ t D.b ∧
    (letI : NeZero (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ)) :=
       s.levelNeZero hs ref 0
     letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
     letI : LinearOrder (InitialLabel (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ))) :=
       (D.initial ref).order
     letI : LinearOrder (InitialLabel (s.sideAt ref 0)) := (D.initial ref).order
     let p := (D.initial ref).data
     Hist.RuleProperties p C P c₀ cPath ∧ Hist.RuleSmooth p C P ∧
       Hist.InitialStep p t ∧ p.b = s.β ∧
       (D.laws ref).Zinitial = fun q => p.Z ∅ (Hist.spinState q)) ∧
    (∀ i : Fin s.J,
      letI := (D.steps ref i).order
      let p := (D.steps ref i).data
      let g := s.grid hs ref i
      Hist.RuleProperties p C P c₀ cPath ∧ Hist.RuleSmooth p C P ∧
      Hist.ObservationStep g p φ t ((D.laws ref).U i.castSucc) ((D.laws ref).centres i)
        (s.trialRatio D.b i) (D.allocation ref i) ∧
      (D.allocation ref i).Bounds ∧ p.b = D.b i.val ∧
      (D.laws ref).Zstep i = p.Z ∅) ∧
    (letI : NeZero (s.sideAt ref ((Fin.last s.J : Fin (s.J+1)) : ℕ)) :=
       s.levelNeZero hs ref (Fin.last s.J)
     letI : LinearOrder (Bond (s.sideAt ref ((Fin.last s.J : Fin (s.J+1)) : ℕ))) :=
       (D.terminal ref).order
     let p := (D.terminal ref).data
     Hist.RuleProperties p C P c₀ cPath ∧ Hist.RuleSmooth p C P ∧
     Hist.TerminalStep p t ((D.laws ref).U (Fin.last s.J)) a₂ cut ∧
     p.b = D.b s.J ∧ (D.laws ref).Zterminal = fun q => p.Z ∅ (Hist.spinState q))

/-- The per-level bounds include the terminal level, where there is no
outgoing observation and no prediction estimate. -/
def Chain.LevelBounds (D : Chain s hs) (t : Tests) (F : FormClass)
    (κ₀ : ℕ → Lattice → ℝ) (h CL csp η α A E cK : ℝ)
    (M : ℕ → ℝ) (M' p : ℝ) (s₀ : ℕ) : Prop :=
  ∀ i : Fin (s.J+1),
    (∀ ref, letI := s.levelNeZero hs ref i
      StepRegular t.τ csp (D.b i.val) M M' p ((D.laws ref).U i) (D.K ref i) ∧
      IncrementMatch true t.τ 1 η s₀ ((D.laws ref).U i) ((D.laws ref).U i)) ∧
    (letI := s.levelNeZero hs false i
     letI := s.levelNeZero hs true i
     ReferenceSymmetry t.τ ((D.laws true).U i) ∧
     IncrementMatch false t.τ 1 η s₀ ((D.laws false).U i) ((D.laws true).U i)) ∧
    ReferenceBound F h CL (D.b i.val) (D.κ i) (κ₀ i.val) ∧
    D.K true i = planeFold (s.sideAt true i) (convKer (D.κ i)) ∧
    (letI := s.levelNeZero hs false i
     StripBound s.L α A E cK (D.K false i)
       (planeFold (s.sideAt false i) (convKer (D.κ i)))) ∧
    (0 < i.val → driftAffine (D.κ i) = 1)

def Chain.ClockBounds (D : Chain s hs) (C C₁ c ρ : ℝ) : Prop :=
  s.TrialStrengths D.b ∧ s.BufferBound D.b C₁ ∧
  (∀ i : ℕ, i ≤ s.J → s.H ≤ D.b i) ∧
  (∀ i : Fin s.J,
    |D.b (i.val+1 : ℕ) - D.b i.val + stiffGamma s.n s.L +
      stiffGamma s.n s.L / (2*Real.pi*D.b i.val)| ≤
      C * (ρ^i.val + (D.b i.val)^(-(3/2 : ℝ)) +
        Real.exp (-c*s.sideAt true (i.val+1)))) ∧
  (∀ i : ℕ, i ≤ s.J →
    |logLength s.n (D.b i) - logLength s.n s.β + i*Real.log s.L| ≤ C₁ ∧
    (s.H + (s.J-i : ℕ))/C ≤ D.b i ∧ D.b i ≤ C*(s.H+(s.J-i : ℕ))) ∧
  D.b s.J ≤ s.H+C

/-- The actual predictions, including the latest input of any nonterminal
step (P2:L2363–2379,L2948–2953). The centre witnesses are joint with the
histories stored in the chain. -/
def Chain.ObservationBounds (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests)
    (c B a csp Cc ac : ℝ) (j : ℕ) (Ader : ℕ → ℝ) : Prop :=
  ∀ ref (i : Fin s.J), let g := s.grid hs ref i
    let I := D.incoming ref i
    g.Legal ∧ IsQuadratic c B csp I.K ∧
    (∀ f, c * (dirichlet f + (∑ x, f x^2)/(g.L : ℝ)^2) ≤ quadratic (g.A φ I.K) f) ∧
    (∀ x, ∑ y, |g.A φ I.K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) ∧
    g.A φ I.K * g.P φ I.K = (g.Q φ).transpose ∧
    g.PredictionBound φ I.K a B ∧ (∀ x, ∑ Y, g.P φ I.K x Y = 1) ∧
    (∀ x y, |g.C φ I.K x y| ≤ B * (g.L : ℝ)^2 *
      Real.exp (-a * siteDist x y / g.L)) ∧
    (∃ Sstar, CompactCentreEstimates g φ I (D.b i.val) t.τ t.kpen t.δ t.σ
      Cc ac Ader j Sstar ((D.laws ref).centres i)) ∧
    (ref = true → g.ReferenceCentres t.τ ((D.laws ref).centres i))

end
end SigmaModel.Stiff
