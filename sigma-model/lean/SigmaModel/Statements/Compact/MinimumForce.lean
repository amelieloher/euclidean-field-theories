module

public import SigmaModel.Defs.Compact.Energy

/-!
# l.cpt.centres/min (force and Hessian), P2:L1029–1047

Separate the mixed quadratic cancellation and geometric Taylor estimate from
the contraction and implicit differentiation. The moving tangent ball is
guarded by the coordinate-domain statement, including positive block means.
-/

@[expose] public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel

def CompactCoordinateDomain.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar : ℝ, 0 < cstar → 0 < Cstar →
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ (g : Grid) (K : Matrix g.X g.X ℝ),
      g.Legal → g.L = L → g.PredictionBound φ K cstar Cstar →
      (∀ x, ∑ Y, g.P φ K x Y = 1) →
      g.CoordinateDomain (n := n) φ K τ

def CompactMinimumForce.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar csp : ℝ, 0 < cstar → 0 < Cstar → 0 < csp →
    ∀ L : ℕ, 10 ≤ L → ∀ C rate : ℝ, 0 < C → 0 < rate →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ (g : Grid) (I : Incoming g n),
      g.Legal → g.L = L →
      IsRegularEnergy τ C rate I.U → IsScalarHessian I.U I.K →
      IsQuadratic cstar Cstar csp I.K → g.PredictionBound φ I.K cstar Cstar →
      (∀ x, ∑ Y, g.P φ I.K x Y = 1) →
      g.A φ I.K * g.P φ I.K = (g.Q φ).transpose →
      g.CoordinateDomain (n := n) φ I.K τ →
    ∀ V ∈ chart (8 * τ), ∀ T : Config g.X n,
      (∀ x, (T x : Amb n) = g.T φ I.K V x) →
      let W := fun z : TangentCoords T => g.W φ b I.U V z
      (∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
        |fderiv ℝ W 0 (Pi.single x v)| ≤ D * τ ^ 3) ∧
      ∀ (z : TangentCoords T), (∀ x, ‖z x‖ ≤ τ / 32) →
      ∀ x y (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)),
        ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |iteratedFDeriv ℝ 2 W z ![Pi.single x v, Pi.single y w] -
          g.A φ I.K x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
          D * (τ ^ 2 + b⁻¹) * Real.exp (-η * siteDist (g.index x) (g.index y))

end SigmaModel
