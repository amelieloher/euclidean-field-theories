module

public import SigmaModel.Defs.Step.Prefix
public import SigmaModel.Statements.Bg.Lp.MixedNorm

/-!
# Prediction matrices and cell bands

l.lift.square/pred, l.lift.square/sum and e.lift.bands, L4170–L4211, L4224–L4236.
The matrices act on the left. A forward edge is indexed by its initial site and orientation.
Cell averages use counting measure on sites and keep orientations separate.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory

namespace SigmaModel

universe u v w

noncomputable section

/-- A finite real kernel acting on a random array, with the output label first. -/
def liftKernelAct {X : Type u} {Y : Type v} {Ω : Type w} [Fintype Y]
    {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (K : X → Y → ℝ) (F : Y → Ω → E) (x : X) (ω : Ω) : E :=
  ∑ y, K x y • F y ω

/-- The forward spatial difference, including edges crossing the period. -/
def liftSpatialGrad {G : Type} {Ω : Type v} {E : Type w}
    [AddCommGroup G] [Sub E] (step : Fin 2 → G) (F : G → Ω → E)
    (e : EdgeOf G) (ω : Ω) : E :=
  F (e.1 + step e.2) ω - F e.1 ω

namespace TorusChain

variable (X : TorusChain)

/-- The finite prediction from level `i + m` to level `i`, folded in the source label. -/
def liftPred (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (i m : ℕ) :
    Matrix (X.Grp i) (X.Grp (i + m)) ℝ :=
  Matrix.of (foldKernel (X.per i).lift (X.per (i + m)).proj (predChain g C i m))

/-- The ancestor of a wrapped fine site, read by folding its bulk ancestor. -/
def liftAncestor (g : ℕ → StepGrid) (i m : ℕ) (x : X.Grp i) : X.Grp (i + m) :=
  (X.per (i + m)).proj (ancestor g i ((X.per i).lift x) m)

/-- Matrix of the gradient prediction, including wrapped forward differences. -/
def liftGradPred (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ) (i m : ℕ) :
    Matrix (EdgeOf (X.Grp i)) (X.Grp (i + m)) ℝ :=
  Matrix.of (gradKer (X.per i).step) * X.liftPred g C i m

/-- The band at depth `h`, with the last band equal to its cell average (L4196). -/
def liftBand (g : ℕ → StepGrid) (i k h : ℕ) :
    Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp i)) ℝ :=
  open Classical in
  let avg := fun m => Matrix.of fun (e f : EdgeOf (X.Grp i)) =>
    let a := X.liftAncestor g i m
    if e.2 = f.2 ∧ a e.1 = a f.1 then
      ((Finset.univ.filter (fun x => a x = a e.1)).card : ℝ)⁻¹
    else 0
  if h < k then avg h - avg (h + 1) else avg h

end TorusChain
end
end SigmaModel
