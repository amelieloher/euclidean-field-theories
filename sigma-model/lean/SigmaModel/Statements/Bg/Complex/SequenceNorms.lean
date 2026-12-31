module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# b.sequence-norms

`x.s16.excess` uses log-convexity and decreasing power norms at real time
(L7115–L7119). `t.count.trace/doubling` uses the normalized concentration ratio
and the time derivative (L7249–L7262). The positive trace-class row transfer
provides summability at time one. Rescaling by the top eigenvalue places the
spectrum in [0,1] and adds only a linear term to the original log trace.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace SigmaModel.Bg

/-- The input `b` is a positive summable exponent. The strictly positive eigenvalue
ensures a positive trace at each eligible exponent. -/
def SequenceNorms.Stmt : Prop :=
  ∀ {ι : Type*} (b : ℝ) (ev : ι → ℝ), 0 < b →
    (∀ i, 0 ≤ ev i ∧ ev i ≤ 1) → (∃ i, 0 < ev i) →
    Summable (fun i => (ev i) ^ b) →
    let Z := fun t : ℝ => ∑' i, (ev i) ^ t
    (∀ t ≥ b, Summable (fun i => (ev i) ^ t) ∧ 0 < Z t) ∧
    ConvexOn ℝ (Ici b) (fun t => Real.log (Z t)) ∧
    AntitoneOn (fun t => (Z t) ^ (1 / t)) (Ici b) ∧
    ∀ t > b,
      Summable (fun i => (ev i) ^ t * Real.log (ev i)) ∧
      HasDerivAt (fun u => Real.log (Z u))
        ((∑' i, (ev i) ^ t * Real.log (ev i)) / Z t) t

/-- The input `t` is the time in L7249–L7252. The top eigenvalue one identifies the
largest probability as the reciprocal trace. See `S16.ratio_le` in `s16/Slit.lean`. -/
def SequenceNormRatio.Stmt : Prop :=
  ∀ {ι : Type*} (t : ℝ) (ev : ι → ℝ), 0 < t →
    (∀ i, 0 ≤ ev i ∧ ev i ≤ 1) → (∃ i, ev i = 1) →
    Summable (fun i => (ev i) ^ t) →
    let Z := ∑' i, (ev i) ^ t
    let p := fun i => (ev i) ^ t / Z
    0 < Z ∧ HasSum p 1 ∧
      Summable (fun i => (p i) ^ 2) ∧
      (∑' i, (p i) ^ 2) = (∑' i, (ev i) ^ (2 * t)) / Z ^ 2 ∧
      (∑' i, (p i) ^ 2) ≤ 1 / Z

end SigmaModel.Bg
