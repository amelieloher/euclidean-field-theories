module

public import SigmaModel.Statements.Bg.Forms.Core
public import SigmaModel.Statements.Bg.Forms.HilbertComplex
public import SigmaModel.Statements.Bg.Forms.Mixed

/-!
# b.hodge

The Hodge operators of a smooth positive density on a finite product of spheres, with site speeds
(paper, L228–L241, L4725–L4749, L7400–L7407). `FormsHodge` collects what the later sections use. It
is assembled in `Statements/FormCalc/Assembly.lean` from the named parts in `Bg/Forms/Complex.lean`,
`Core.lean`, `Mixed.lean` and `HilbertComplex.lean`, so it has no proof of its own.

Users: e.field.score, l.range.wave, l.scr.wave, p.range.heat/i, p.scr.decrease,
u.s1719.corr-limit, x.s1719.wave. On the plane only the gradient graph is used
(`SigmaModel.gradGraph` with `Bg.SpectrumWaveGraph`), and one-forms occur in finite boxes with
exterior spins.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace SigmaModel.Bg

open FormCalc Spectrum

/-- b.hodge. For every degree the closed graphs of `d_w` and of `(δ_w, d_w)` carry a form calculus,
so `ℒ = δ_w d_w` on functions and `ℋ_{p+1} = d_w δ_w + δ_w d_w` on forms are nonnegative
self-adjoint operators, and every bounded function of them commutes with `d_w` and `δ_w`. -/
def FormsHodge.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (U : (ι → Amb n) → ℝ), ContDiff ℝ ∞ U →
    ∀ w : ι → ℝ, let ν := expLaw U
    (∀ p, IsClosedGraph (extGraph ℂ ν w p)) ∧
    (∀ p, IsClosedGraph (F := PairSp ℂ ν p) (hodgeGraph ℂ ν w p)) ∧
    ∃ (P₀ : (NNReal → ℂ) → FormSp ℂ ν 0 →L[ℂ] FormSp ℂ ν 0)
      (P : ∀ p, (NNReal → ℂ) → FormSp ℂ ν (p + 1) →L[ℂ] FormSp ℂ ν (p + 1)),
      IsFormCalculus (extGraph ℂ ν w 0) P₀ ∧
      (∀ p, IsFormCalculus (F := PairSp ℂ ν p) (hodgeGraph ℂ ν w p) (P p)) ∧
      ∀ m, IsSymbol m →
        (∀ f T, WithLp.toLp 2 (f, T) ∈ extGraph ℂ ν w 0 →
          WithLp.toLp 2 (P₀ m f, P 0 m T) ∈ extGraph ℂ ν w 0) ∧
        (∀ T f, GraphAdjoint (extGraph ℂ ν w 0) T f →
          GraphAdjoint (extGraph ℂ ν w 0) (P 0 m T) (P₀ m f)) ∧
        ∀ p, (∀ V T, WithLp.toLp 2 (V, T) ∈ extGraph ℂ ν w (p + 1) →
            WithLp.toLp 2 (P p m V, P (p + 1) m T) ∈ extGraph ℂ ν w (p + 1)) ∧
          ∀ T V, GraphAdjoint (extGraph ℂ ν w (p + 1)) T V →
            GraphAdjoint (extGraph ℂ ν w (p + 1)) (P (p + 1) m T) (P p m V)

/-- The gap of the gradient at fixed finite volume, for functions with mean zero. The constant
depends on `ι`, `n` and `U`. The density is bounded above and below, so it suffices to treat the
product area, where the variance is subadditive over the sites; on one sphere join two points by a
rotation of bounded angle. -/
def FiniteGap.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n : ℕ), 2 ≤ n →
    ∀ U : (ι → Amb n) → ℝ, ContDiff ℝ ∞ U → let ν := expLaw U
    ∃ c > 0, ∀ (f : FormSp 𝕜 ν 0) (T : FormSp 𝕜 ν 1),
      WithLp.toLp 2 (f, T) ∈ extGraph 𝕜 ν (fun _ => 1) 0 →
      ⟪cls ν (fun _ => funArr 1), f⟫_𝕜 = 0 → c * ‖f‖ ^ 2 ≤ ‖T‖ ^ 2

end SigmaModel.Bg
