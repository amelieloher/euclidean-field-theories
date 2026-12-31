module

public import SigmaModel.Defs.Mass.Cylinder
public import SigmaModel.Defs.Cluster.Screening
public import Mathlib.Probability.Moments.Covariance

/-!
# p.mass.cylinder and u.s1415.topsimple (L6557–L6579, L7282–L7286, L7820)

The row law uses `CountSpectrum` of Excess. Simplicity and the Hilbert–Schmidt
kernel identity themselves are available from `Bg.Jentzsch` and `CountHS`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

namespace SigmaModel

/-- u.s1415.topsimple, L6560 and L6570–L6572. The top mode is invariant under
simultaneous spin rotations by positivity and simplicity. The trace-norm tail
is the positive sum `D.excited` at integer times. Use `Bg.JentzschTail.Stmt`
and `CountHS.Stmt` at every legal width. -/
def MassCylinderTop.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β → ∀ w : ℕ, 3 ≤ w →
  ∀ D : CountSpectrum n β w,
    (∃ ψ : C(Config (Fin w) n, ℝ), D.IsGroundState ψ ∧
      ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
        (fun q => ψ (rotConfig g q)) =ᵐ[productUnif (Fin w) n] ψ) ∧
    Tendsto (fun j : ℕ => D.excited (j + 2 : ℕ)) atTop (𝓝 0)

/-- u.s1415.topsimple, L6572–L6576. At fixed width and fixed positive separation,
the periodic covariance tends to the cylinder moment. The continuous row test
and its product with the continuous ground state are bounded. Use
`MassCylinderTop.Stmt`, `CountHS.Stmt` and `Bg.TraceTwoInsertion.Stmt`. -/
def MassCylinderCovarianceLimit.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ β : ℝ, 0 < β →
  ∀ (w : ℕ) [NeZero w], 3 ≤ w → ∀ (D : CountSpectrum n β w)
    (ψ : C(Config (Fin w) n, ℝ)), D.IsGroundState ψ →
  ∀ (F : C(Config (Fin w) n, ℝ)) (t : ℕ), 1 ≤ t →
  ∀ f : Bg.OperatorL2 (productUnif (Fin w) n),
    f =ᵐ[productUnif (Fin w) n] (fun q =>
      (((F q - ∫ v, F v * (ψ v) ^ 2 ∂productUnif (Fin w) n) * ψ q : ℝ) : ℂ)) →
    Tendsto (fun s : ℕ =>
      covariance (fun q => F (massCylinderRow 0 q)) (fun q => F (massCylinderRow t q))
        (torusLaw β (s + 3) w n)) atTop (𝓝 (⟪f, (D.normalized ^ t) f⟫_ℂ).re)

/-- p.mass.cylinder, L6572–L6576. At fixed polynomial and width the prefactor may
depend on both. Use `MassCylinderCovarianceLimit.Stmt`, `ScreenDecay.Stmt` and
`TorusPolynomialComparison.Stmt` on disjoint rows. Positivity comes from
`RowTrace.Stmt`. -/
def MassCylinderMoments.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ H ≥ H₀, ∃ (j₀ A₀ : ℕ) (c β₀ : ℝ), 1 ≤ A₀ ∧ 0 < c ∧ H ≤ β₀ ∧
    ∀ β ≥ β₀, j₀ ≤ gridTop n L H β ∧
    ∀ a w : ℕ, A₀ ≤ 2 ^ a → w = 2 ^ a * screenBase n L j₀ H β → 3 ≤ w →
    ∀ (D : CountSpectrum n β w) (ψ : C(Config (Fin w) n, ℝ)), D.IsGroundState ψ →
    ∀ P : MvPolynomial (Fin w × Fin n) ℝ,
    let F := massRowPolynomial P
    ∀ f : Bg.OperatorL2 (productUnif (Fin w) n),
      f =ᵐ[productUnif (Fin w) n] (fun q =>
        (((F q - ∫ v, F v * (ψ v) ^ 2 ∂productUnif (Fin w) n) * ψ q : ℝ) : ℂ)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
        0 ≤ (⟪f, (D.normalized ^ t) f⟫_ℂ).re ∧
        (⟪f, (D.normalized ^ t) f⟫_ℂ).re ≤ C * Real.exp (-(c * t / rBeta n β))

/-- p.mass.cylinder, L6561–L6567 and L6578. Use `MassCylinderMoments.Stmt`,
log-convex moments and weighted polynomial density. The norm estimate is the
restriction to the orthogonal complement of the ground state. The spectral
form is used directly by `CountWidthSeed.Stmt`. -/
def MassCylinder.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ H ≥ H₀, ∃ (j₀ A₀ : ℕ) (c β₀ : ℝ), 1 ≤ A₀ ∧ 0 < c ∧ H ≤ β₀ ∧
    ∀ β ≥ β₀, j₀ ≤ gridTop n L H β ∧
    ∀ a w : ℕ, A₀ ≤ 2 ^ a → w = 2 ^ a * screenBase n L j₀ H β → 3 ≤ w →
    ∀ D : CountSpectrum n β w,
      (∀ i, i ≠ D.top → D.weight i ≤ Real.exp (-c / rBeta n β)) ∧
      ∀ f, ⟪D.basis D.top, f⟫_ℂ = 0 →
        ‖D.normalized f‖ ≤ Real.exp (-c / rBeta n β) * ‖f‖

end SigmaModel
