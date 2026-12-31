module

public import SigmaModel.Statements.Bg.Oper.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# b.wave

`l.scr.wave` uses the zero-data Duhamel bound on each compressed nonnegative operator (L5974–L5987), and
`l.range.wave` the same bound at L7423. The operator is given by the closed graph of its form, as in the
spectral package. No eigenbasis is assumed. The source of the projected equation is the continuous coupling
from the preceding layer.
-/

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory

namespace SigmaModel.Bg

/-- Weak solution of `Z'' + H Z = F`, `Z 0 = x`, `Z' 0 = v` (L5975). `H` is the nonnegative operator of
the form with graph `G`. The equation is tested on the operator domain: `d` is the derivative of `f`
and `h = H f`. -/
structure IsWave {𝕜 E K : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    (G : Submodule 𝕜 (WithLp 2 (E × K))) (x v : E) (F Z : ℝ → E) : Prop where
  cont : Continuous Z
  weak : ∀ (f h : E) (d : K), WithLp.toLp 2 (f, d) ∈ G → GraphAdjoint G d h →
    ∃ p : ℝ → 𝕜, (∀ t, HasDerivAt (fun s => ⟪f, Z s⟫_𝕜) (p t) t) ∧
      (∀ t, HasDerivAt p (⟪f, F t⟫_𝕜 - ⟪h, Z t⟫_𝕜) t) ∧ ⟪f, Z 0⟫_𝕜 = ⟪f, x⟫_𝕜 ∧ p 0 = ⟪f, v⟫_𝕜

/-- The Duhamel bound with constant one in both time directions, and uniqueness (L5984–L5987). -/
def WaveBound.Stmt : Prop :=
  ∀ {𝕜 E K : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (G : Submodule 𝕜 (WithLp 2 (E × K))), IsClosed (G : Set (WithLp 2 (E × K))) →
    Dense {f : E | ∃ d : K, WithLp.toLp 2 (f, d) ∈ G} →
    ∀ (x v : E) (F : ℝ → E), Continuous F →
      (∀ Z, IsWave G 0 v F Z → ∀ t, ‖Z t‖ ≤ |t| * ‖v‖ + |∫ u in (0 : ℝ)..t, |t - u| * ‖F u‖|) ∧
      ∀ Z Z', IsWave G x v F Z → IsWave G x v F Z' → Z = Z'

/-- A solution for `G` solves the equation of the compression `G'`, with the bounded mixed part `C` as a
source (L5983). `J` is the inclusion of the smaller space. -/
def WaveCompress.Stmt : Prop :=
  ∀ {𝕜 E K E' K' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K']
    (G : Submodule 𝕜 (WithLp 2 (E × K))) (G' : Submodule 𝕜 (WithLp 2 (E' × K'))) (J C : E' →L[𝕜] E),
    (∀ (f h : E') (d : K'), WithLp.toLp 2 (f, d) ∈ G' → GraphAdjoint G' d h →
      ∃ d' : K, WithLp.toLp 2 (J f, d') ∈ G ∧ GraphAdjoint G d' (J h + C f)) →
    ∀ (x v : E) (F Z : ℝ → E), IsWave G x v F Z →
      IsWave G' (J.adjoint x) (J.adjoint v) (fun t => J.adjoint (F t) - C.adjoint (Z t))
        (fun t => J.adjoint (Z t))

end SigmaModel.Bg
