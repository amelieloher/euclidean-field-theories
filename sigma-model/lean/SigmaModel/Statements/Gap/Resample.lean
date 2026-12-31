module

public import SigmaModel.Defs.Gap.Rectangles

/-!
# l.gap.overlap, u.gap.bisect, p.gap.resample
P2:L6059–6164. On the selected countable family both limits and constants
are uniform in its index. The final proposition uses the joint h,beta limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- Influence in both directions of a legal overlap split. P2:L6061–6067.
Small lengths are included only when the overlaps exist. -/
def GapOverlap.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → ∃ C > (0 : ℝ),
    ∀ j, let v := F j
    ∀ (D : Rectangle v.w) (axis : Bool) (k b : ℕ),
      D.legalSplit axis k b → D.longest ≤ b*b → (b-1)*(b-1) < D.longest →
      ∀ q q' : v.Array,
      let (P,Q) := D.ends axis k b
      let E := Finset.univ \ D.sites
      ((∀ x ∈ E, q x = q' x) →
        Bg.tv (marginal (v.given (E ∪ P) q) Q)
          (marginal (v.given (E ∪ P) q') Q) ≤
          ENNReal.ofReal (C*(D.longest:ℝ)^(-10:ℝ))) ∧
      ((∀ x ∈ E, q x = q' x) →
        Bg.tv (marginal (v.given (E ∪ Q) q) P)
          (marginal (v.given (E ∪ Q) q') P) ≤
          ENNReal.ofReal (C*(D.longest:ℝ)^(-10:ℝ)))

/-- Uniform variance tensorisation on selected-family rectangles.
P2:L6117–6162. The conditional law fixes all off-rectangle coordinates;
conditional variance can be used for arbitrary L² representatives. -/
def GapBisect.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → ∃ C > (0 : ℝ),
    ∀ j, let v := F j
    ∀ (D : Rectangle v.w), D.allowed → ∀ q : v.Array,
      let μ := v.given (Finset.univ \ D.sites) q
      ∀ f : v.Array → ℝ, MemLp f 2 μ →
        variance f μ ≤ C*∑ z ∈ D.sites, v.siteVariance μ f z

/-- Uniform resampling from the joint local-law limit, via selection of a
counterexample sequence. P2:L6102–6115, L6161–6164. This form permits arbitrary
indices for the admissible actual grids (including the period). -/
def GapResample.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (I : Type) (v : I → VertexLaw X) (β : I → ℝ) (C c : ℝ),
    0 < C → 0 < c →
    (∀ i, 3 ≤ (v i).w ∧ (v i).increments C c ∧ (v i).parallel C c) →
    (∀ u : ℕ, ∀ ε > (0 : ℝ), ∃ h₀ : ℕ, ∃ β₀ : ℝ,
      ∀ i h, h₀ ≤ h → 1 ≤ h → β₀ ≤ β i → 2*h ≤ (v i).w →
        ∀ o q, (v i).localError o h u q ≤ ε) →
    ∃ C' β₀ : ℝ, 0 < C' ∧ 0 < β₀ ∧ ∀ i, β₀ ≤ β i →
      ∀ f : (v i).Array → ℝ, MemLp f 2 (v i).law →
        variance f (v i).law ≤ C'*∑ z, (v i).siteVariance (v i).law f z

end SigmaModel
