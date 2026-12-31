module

public import SigmaModel.Defs.Euclid.Flow
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# Common-noise coupling and response comparison
b.clk-stationary-coupling, P2:L2510–2515, L2570–2586, L2670–2676,
L3184–3188, L3553–3560. The joint stationary law is chosen before test sources
and p. All norms refer to its true two Gibbs marginals.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- A finite-volume stationary joint law of two coordinate diffusions. For example,
couple at time T from independent Gibbs marginals and use contraction to get the
Wasserstein limit. The marginals are fixed and no uniform upper Hessian bound is needed. -/
def EuclidPairExists.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W V : EuclidCoords ι d → ℝ) (N : EuclidNoise ι d) (X Y : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → EuclidPotential V γ →
    X.IsSolution N W → Y.IsSolution N V →
    ∃ ν : Measure (EuclidCoords ι d × EuclidCoords ι d),
      Bg.IsCoupling (euclidLaw b W) (euclidLaw b V) ν ∧ EuclidPairStationary N X Y ν

/-- P2:L2570–2573. Only the perturbation force under the modified marginal occurs.
In particular no smallness assumption on the wall's force under the regular law. -/
def EuclidPairDistance.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M b : ℝ) (W V : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (N : EuclidNoise ι d) (X Y : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → EuclidPotential V γ →
    EuclidRange W B a M → X.IsSolution N W → Y.IsSolution N V →
    ∀ ν : Measure (EuclidCoords ι d × EuclidCoords ι d),
      Bg.IsCoupling (euclidLaw b W) (euclidLaw b V) ν → EuclidPairStationary N X Y ν →
      ∀ p : ℝ≥0, 2 ≤ p → ∀ x,
        MemLp (fun z => euclidSite (z.2 - z.1) x) (p : ℝ≥0∞) ν ∧
        euclidLp ν p (fun z => euclidSite (z.2 - z.1) x) ≤
          ∑ y, euclidKernel γ a M x y *
            euclidLp (euclidLaw b V) p (fun z => euclidSite (euclidGrad (V-W) z) y)

/-- Hilbert–Schmidt block of a Hessian; its norm dominates the operator norm
with no dimension-dependent factor. -/
def euclidHessianBlock {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (W : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) (x y : ι) :
    EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 (fun kl => euclidHess W z (x,kl.1) (y,kl.2))

/-- The pathwise Duhamel formula before taking moments. -/
def EuclidPropagatorDifference.Stmt : Prop :=
  ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (d : ℕ) (γ : ℝ) (W V : EuclidCoords ι d → ℝ)
    (X Y : Ω → ℝ → EuclidCoords ι d) (G H : EuclidPropagator Ω ι d),
    EuclidPotential W γ → EuclidPotential V γ →
    (∀ ξ, Continuous (X ξ) ∧ Continuous (Y ξ)) →
    G.IsSolution W X → H.IsSolution V Y →
    ∀ ξ s t, s ≤ t → ∀ c e,
      H ξ t s c e - G ξ t s c e =
        -(∫ r in s..t, ∑ i, ∑ k, H ξ t r c i *
          (euclidHess V (Y ξ r) i k - euclidHess W (X ξ r) i k) * G ξ r s k e)

/-- P2:L2577–2586: compare the two exact weak vector inverses on the same
stationary coupling. The difference of Hessians in L^{2p} is multiplied by the
regular source in L^{2p}; two propagator integrals give K². The source difference
uses Lp. This holds for every source, hence simultaneously for all velocities. -/
def EuclidPairResponse.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M b : ℝ) (W V : EuclidCoords ι d → ℝ) (B C : ι → ι → ℝ)
    (N : EuclidNoise ι d) (X Y : EuclidFlow N),
    0 < b → N.IsBrownian b → EuclidPotential W γ → EuclidPotential V γ →
    EuclidRange W B a M → EuclidRange V C a M → X.IsSolution N W → Y.IsSolution N V →
    ∀ ν : Measure (EuclidCoords ι d × EuclidCoords ι d),
      Bg.IsCoupling (euclidLaw b W) (euclidLaw b V) ν → EuclidPairStationary N X Y ν →
      ∀ (f h : EuclidCoords ι d → EuclidCoords ι d),
        (∀ c, Bg.HasPolynomialJets (fun z => f z c)) →
        (∀ c, Bg.HasPolynomialJets (fun z => h z c)) →
        ∀ u du v dv,
          EuclidSolves (j := 1) b W (fun z A => f z (A 0)) u du →
          EuclidSolves (j := 1) b V (fun z A => h z (A 0)) v dv →
          let U := fun z c => u z (fun _ => c)
          let Vv := fun z c => v z (fun _ => c)
          let K := euclidKernel (ι := ι) γ a M
          ∀ p : ℝ≥0, 2 ≤ p → ∀ x,
            MemLp (fun z => euclidSite (Vv z.2 - U z.1) x) (p : ℝ≥0∞) ν ∧
            euclidLp ν p (fun z => euclidSite (Vv z.2 - U z.1) x) ≤
              (∑ y, K x y * euclidLp ν p (fun z => euclidSite (h z.2 - f z.1) y)) +
              ∑ y, ∑ z, ∑ k, K x y * K z k *
                euclidLp ν (2*p) (fun t =>
                  euclidHessianBlock V t.2 y z - euclidHessianBlock W t.1 y z) *
                euclidLp (euclidLaw b W) (2*p) (fun t => euclidSite (f t) k)

/-- P2:L2670–2677: compare joint cumulants on a single coupling by telescoping
each subproduct. The explicit finite partition count is independent of volume
and the wall index. All moments used here are finite; no exponential moments. -/
def EuclidCumulantCompare.Stmt : Prop :=
  ∀ {X Y J : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)),
    IsProbabilityMeasure π → Bg.IsCoupling μ ν π →
    ∀ (f : J → X → ℝ) (g : J → Y → ℝ) (p : ℝ≥0) (A ε : ℝ),
      (Fintype.card J : ℝ≥0) ≤ p → 0 ≤ A → 0 ≤ ε →
      (∀ j, MemLp (f j) (p : ℝ≥0∞) μ ∧ MemLp (g j) (p : ℝ≥0∞) ν ∧
        euclidLp μ p (f j) ≤ A ∧ euclidLp ν p (g j) ≤ A ∧
        MemLp (fun z => g j z.2 - f j z.1) (p : ℝ≥0∞) π ∧
        euclidLp π p (fun z => g j z.2 - f j z.1) ≤ ε) →
      |Bg.jointCumulant ν g - Bg.jointCumulant μ f| ≤
        (∑ P : Finpartition (univ : Finset J), ((P.parts.card - 1).factorial : ℝ)) *
          Fintype.card J * A^(Fintype.card J-1) * ε


end

end SigmaModel
