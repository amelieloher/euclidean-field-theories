module

public import SigmaModel.Defs.Euclid.Basic

/-!
# Weak tensor inverse and weighted bounds
b.clk-tensor-resolvent, b.grad.euclideanCore, P2:L2507–2509, L2566–2569,
L2616–2624, L3169–3177. The domain includes constants via polynomial tests.
Use the closed weak derivative graph, Lax–Milgram and symmetric conjugation.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal ContDiff

namespace SigmaModel

noncomputable section

/-- Cutoff and mollification in the positive smooth density. This gives the form
domain needed for existence and uniqueness, without choosing an unproved inverse. -/
def EuclidSobolevCore.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d j : ℕ)
    (γ b : ℝ) (W : EuclidCoords ι d → ℝ),
    0 < b → EuclidPotential W γ →
    ∀ u du, EuclidWeakJet (j := j) b W u du →
      let μ := euclidLaw b W
      ∀ ε : ℝ, 0 < ε →
        ∃ v : EuclidCoords ι d → EuclidTensor ι d j,
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
          (∑ A, euclidLp μ 2 (fun z => u z A - v z A)) +
            (∑ A, ∑ c, euclidLp μ 2
              (fun z => du z A c - Bg.coordDeriv c (fun t => v t A) z)) < ε

/-- Existence on the actual closed vector/tensor form domain. The upper Hessian
bound at fixed volume is sufficient here. -/
def EuclidInverseExists.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d j : ℕ)
    (γ b : ℝ) (W : EuclidCoords ι d → ℝ),
    0 < j → 0 < b → EuclidPotential W γ →
    ∀ f : EuclidCoords ι d → EuclidTensor ι d j,
      (∀ A, MemLp (fun z => f z A) 2 (euclidLaw b W)) →
      ∃ u du, StronglyMeasurable u ∧ StronglyMeasurable du ∧ EuclidSolves b W f u du

/-- Uniqueness in the measure and the unweighted energy estimate. The second bound
is the pairing used for Poincaré, so it has exactly the factor (j γ)⁻¹. -/
def EuclidInverseEnergy.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d j : ℕ)
    (γ b : ℝ) (W : EuclidCoords ι d → ℝ),
    0 < j → 0 < b → EuclidPotential W γ →
    ∀ f u du, EuclidSolves (j := j) b W f u du →
      let μ := euclidLaw b W
      (∫ z, ∑ A, u z A * f z A ∂μ) ≤
        (j * γ)⁻¹ * (∫ z, ∑ A, f z A ^ 2 ∂μ) ∧
      (∀ u' du', EuclidSolves b W f u' du' →
        u =ᵐ[μ] u' ∧ du =ᵐ[μ] du')

/-- The symmetric part after conjugation by exp(w), P2:L2566. The rate uses the
weighted second moment and is independent of the (possibly very large) diagonal. -/
def EuclidConjugation.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ),
    EuclidPotential W γ → EuclidRange W B a M →
    ∀ (w : ι → ℝ), (∀ x y, |w x - w y| ≤ euclidRate γ a M * dist x y) →
      ∀ (z v : EuclidCoords ι d),
        γ / 2 * (∑ c, v c ^ 2) ≤
          ∑ c, ∑ e, Real.exp (w c.1 - w e.1) * v c * euclidHess W z c e * v e

/-- Weighted Lp accretivity. Use bounded truncations of |u|^{p-2}u in the closed
form domain, then monotone convergence. Each index supplies its own positive mass. -/
def EuclidWeightedEnergy.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d j : ℕ) (γ a M b : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ),
    0 < j → 0 < b → EuclidPotential W γ → EuclidRange W B a M →
    ∀ (f u : EuclidCoords ι d → EuclidTensor ι d j)
      (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ),
      EuclidSolves b W f u du →
      let μ := euclidLaw b W
      ∀ (p : ℝ≥0) (w : Fin j → ι → ℝ), 2 ≤ p →
        (∀ k x y, |w k x - w k y| ≤ euclidRate γ a M * dist x y) →
        let mul := fun U : EuclidTensor ι d j =>
          (WithLp.toLp 2 (fun A => Real.exp (∑ k, w k (A k).1) * U A) :
            EuclideanSpace ℝ (EuclidIndex ι d j))
        MemLp (fun z => mul (f z)) (p : ℝ≥0∞) μ →
        MemLp (fun z => mul (u z)) (p : ℝ≥0∞) μ ∧
          euclidLp μ p (fun z => mul (u z)) ≤ 2 / (j * γ) *
            euclidLp μ p (fun z => mul (f z))

/-- P2:L2507: the block-entry estimate in summation form. In particular a source
supported in just one ordered block has the claimed operator norm. -/
def EuclidWeightedInverse.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d j : ℕ) (γ a M b : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ),
    0 < j → 0 < b → EuclidPotential W γ → EuclidRange W B a M →
    ∀ (f u : EuclidCoords ι d → EuclidTensor ι d j)
      (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ),
      EuclidSolves b W f u du →
      let μ := euclidLaw b W
      ∀ p : ℝ≥0, 2 ≤ p →
        (∀ y, MemLp (fun z => euclidBlock (f z) y) (p : ℝ≥0∞) μ) →
        ∀ x, MemLp (fun z => euclidBlock (u z) x) (p : ℝ≥0∞) μ ∧
          euclidLp μ p (fun z => euclidBlock (u z) x) ≤
            2 / (j * γ) * ∑ y, Real.exp (-euclidRate γ a M * euclidDist x y) *
              euclidLp μ p (fun z => euclidBlock (f z) y)

/-- Constant weak tests, P2:L3169–3177. The diffusion term disappears exactly. -/
def EuclidInverseMean.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d j : ℕ)
    (γ b : ℝ) (W : EuclidCoords ι d → ℝ),
    0 < j → 0 < b → EuclidPotential W γ →
    ∀ f u du, EuclidSolves (j := j) b W f u du → ∀ A,
      (∫ z, euclidMass W z (u z) A ∂euclidLaw b W) =
        ∫ z, f z A ∂euclidLaw b W

end

end SigmaModel
