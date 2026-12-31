module

public import SigmaModel.Defs.Reflection.Limits

/-!
# x.s1415.planelimit and u.s1415.compact
(L243–L246, L271–L273, L6582–L6585, L7295–L7307)

`Bg.CompactLaws` identifies weak limits using continuous finite-site restrictions.
All torus laws are probability measures by `isProbabilityMeasure_torusLaw`.
The restriction and all symmetry maps here are continuous on the product.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel

/-- L6582–L6585. At fixed temperature a cofinal dyadic sequence is eventually
divisible by any given dyadic full weak period unit. This aligns the carrier with
`IsFullWeakPeriod` for each choice of the regular grid parameters. -/
def DyadicFullWeakLimit.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (L : ℕ), IsDyadic L →
    ∀ H : ℝ, ∀ (mStar : ℕ), IsDyadic mStar → ∀ β : ℝ,
    ∀ μ : ProbabilityMeasure (Config (Site 0 0) n),
      IsDyadicPlaneLimit hn β μ ↔
        ∃ R : ℕ → ℕ, StrictMono R ∧
          (∀ j, IsDyadic (R j + 3) ∧ IsFullWeakPeriod n L mStar H β (R j + 3)) ∧
          Tendsto (fun j => liftedSquareLaw hn β (R j)) atTop (𝓝 μ)

/-- L7307: a limit through all square sides agrees with a dyadic limit.
Use `Bg.CompactLaws` and restrict convergence to dyadic sides. -/
def PlaneLimitAlongDyadic.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (β : ℝ)
    (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsPlaneLimit β μ.1 → IsDyadicPlaneLimit hn β μ

/-- L6582: extract a convergent subsequence of the unfolded square laws at dyadic sides. -/
def DyadicPlaneCompact.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (β : ℝ), 0 < β →
    ∃ μ : ProbabilityMeasure (Config (Site 0 0) n), IsDyadicPlaneLimit hn β μ

/-- L6582: pass translations and the square symmetries from the finite laws to the limit.
The maps act on the plane carrier, with finite-volume equivariance under reduction. -/
def DyadicPlaneSpatialSymmetry.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (β : ℝ) (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit hn β μ →
    ∀ (a : Site 0 0) (g : Bool × Bool × Bool),
      MeasurePreserving (fun q x => q (a + sqMap g x)) μ.1 μ.1

/-- L6582: pass simultaneous orthogonal invariance from the product sphere law
and rotation-invariant bond energy to the local limit. -/
def DyadicPlaneSpinSymmetry.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (β : ℝ) (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit hn β μ →
    ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving (rotConfig g) μ.1 μ.1

end SigmaModel
