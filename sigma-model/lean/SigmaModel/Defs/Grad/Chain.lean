module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Defs.Stiff.Chain

/-!
# x.grad.cost, x.grad.product, x.grad.deletion, x.grad.initialRemoval
P2:L3468,L3497–3514,L3606. Readouts on the actual Stiff chain, using
the pointwise backward laws and their history collections.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.Grad

noncomputable section

variable {s : Schedule} {hs : s.Valid}

def chainWeights (D : Chain s hs) (φ : ℝ → ℝ) : (ref : Bool) → WeightTower s ref
  | true => referenceWeights s hs φ (D.incoming true)
  | false => irregularWeights s hs φ D.b (D.incoming false) (D.incoming true)

def chainTrace (D : Chain s hs) (φ : ℝ → ℝ) (i : Fin s.J) : ℝ :=
  referenceTrace s hs φ (D.incoming true) i

def chainMultiplier (D : Chain s hs) (φ : ℝ → ℝ) (Ecost : ℝ) (i : ℕ) : ℝ :=
  if hi : i < s.J then multiplier s.n s.L (D.b i) (chainTrace D φ ⟨i,hi⟩) Ecost else 1

def chainProduct (D : Chain s hs) (φ : ℝ → ℝ) (Ecost : ℝ) (i : ℕ) : ℝ :=
  multiplierProduct (chainMultiplier D φ Ecost) i

/-- The projected tests `f_i` on the chain: the initial history mean, then at each step the
residual average of the history mean. P2:L3497, L3505, L3606. Not used by a statement. -/
def chainTest (D : Chain s hs) (ref : Bool) (φ : ℝ → ℝ) (t : Tests)
    (f : Config (s.LevelSite ref 0) s.n → ℂ) :
    ∀ i : Fin (s.J+1), Config (s.LevelSite ref i) s.n → ℂ :=
  Fin.induction
    (letI := s.levelNeZero hs ref 0
     letI : LinearOrder (InitialLabel (s.sideAt ref 0)) := (D.initial ref).order
     letI : LinearOrder (InitialLabel (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ))) :=
       (D.initial ref).order
     initialTest (D.initial ref).data f)
    (fun i F V =>
      let g := s.grid hs ref i
      letI := (D.steps ref i).order
      ∫ q, historyMean (D.steps ref i).data F (q,V)
        ∂g.conditionalFine φ t (D.b i.val) ((D.laws ref).U i.castSucc)
          ((D.laws ref).centres i) ((D.laws ref).Zstep i) V)

/-- The gradient cost of `chainTest` at level `i`. P2:L3499–3503. Not used by a statement. -/
def chainGradientCost (D : Chain s hs) (ref : Bool) (φ : ℝ → ℝ) (t : Tests)
    (Kvel : ℝ) (f : Config (s.LevelSite ref 0) s.n → ℂ) (i : Fin (s.J+1)) : ℝ :=
  letI := s.levelNeZero hs ref i
  gradientCost t (D.b i.val) Kvel ((D.laws ref).U i) (chainWeights D φ ref i)
    (chainTest D ref φ t f i)

/-- The variance of `chainTest` under the compact law of level `i`. P2:L3520–3521. Not used by a
statement. -/
def chainVariance (D : Chain s hs) (ref : Bool) (φ : ℝ → ℝ) (t : Tests)
    (f : Config (s.LevelSite ref 0) s.n → ℂ) (i : Fin (s.J+1)) : ℝ :=
  varL2 ((D.laws ref).LevelLaw t D.b i) (chainTest D ref φ t f i)

/-- The residual average of the history removal form at step `i`, about the block `o` or with unit
weights. P2:L3507–3513. Not used by a statement. -/
def chainSiteRemoval (D : Chain s hs) (ref : Bool) (φ : ℝ → ℝ) (t : Tests)
    (u₀ : ℝ) (f : Config (s.LevelSite ref 0) s.n → ℂ)
    (i : Fin s.J) (o : Option (s.grid hs ref i).Y)
    (V : Config (s.grid hs ref i).Y s.n) : ℝ :=
  let g := s.grid hs ref i
  letI := (D.steps ref i).order
  ∫ q, historyRemoval (D.steps ref i).data u₀ o (chainTest D ref φ t f i.castSucc) (q,V)
    ∂g.conditionalFine φ t (D.b i.val) ((D.laws ref).U i.castSucc)
      ((D.laws ref).centres i) ((D.laws ref).Zstep i) V

/-- The removal cost of step `i` with omissions, at the level `i+1`. P2:L3507–3513. Not used by a
statement. -/
def chainRemovalCost (D : Chain s hs) (ref : Bool) (φ : ℝ → ℝ) (t : Tests)
    (u₀ : ℝ) (f : Config (s.LevelSite ref 0) s.n → ℂ) (i : Fin s.J) : ℝ :=
  letI := s.levelNeZero hs ref i.succ
  removalCost t (D.b (i.val+1 : ℕ)) ((D.laws ref).U i.succ)
    (fun o => chainSiteRemoval D ref φ t u₀ f i o)

/-- The removal cost of the initial histories, without residual averaging. P2:L3606. Not used by a
statement. -/
def chainInitialRemoval (D : Chain s hs) (ref : Bool) (t : Tests) (u₀ : ℝ)
    (f : Config (s.LevelSite ref 0) s.n → ℂ) : ℝ :=
  letI := s.levelNeZero hs ref 0
  letI : LinearOrder (InitialLabel (s.sideAt ref 0)) := (D.initial ref).order
  letI : LinearOrder (InitialLabel (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ))) :=
    (D.initial ref).order
  removalCost t s.β ((D.laws ref).U 0) (fun o => initialRemoval (D.initial ref).data u₀ o f)

end
end SigmaModel.Grad
