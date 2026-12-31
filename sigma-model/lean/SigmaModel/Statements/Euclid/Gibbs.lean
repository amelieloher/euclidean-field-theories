module

public import SigmaModel.Defs.Euclid.Basic

/-!
# Gibbs calculus, minimizer and local moments
b.clk-euclidean-ibp, b.grad.euclideanCore, P2:L2500–2506, L2542–2550,
L2708–2724, L3122–3133. The normalizer and polynomial-test domain are
established before using the normalized integrals.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ContDiff NNReal ENNReal Matrix

namespace SigmaModel

noncomputable section

/-- The normalizing integral is positive and finite, and every polynomial jet is in every
finite Lp. The constants in this qualitative result are allowed to see the finite dimension. -/
def EuclidNormalize.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (γ b : ℝ) (W : EuclidCoords ι d → ℝ),
    0 < b → EuclidPotential W γ →
    Integrable (fun z => Real.exp (-b * W z)) ∧ 0 < euclidPartition b W ∧
    IsProbabilityMeasure (euclidLaw b W) ∧
    ∀ f : EuclidCoords ι d → ℝ, Bg.HasPolynomialJets f →
      ∀ p : ℝ≥0, MemLp f (p : ℝ≥0∞) (euclidLaw b W)

/-- Coordinate integration by parts for polynomial tests, including 1 and z_y. -/
def EuclidIBP.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (γ b : ℝ) (W f : EuclidCoords ι d → ℝ),
    0 < b → EuclidPotential W γ → Bg.HasPolynomialJets f →
    let μ := euclidLaw b W
    ∀ c, Integrable (fun z => Bg.coordDeriv c f z) μ ∧
      Integrable (fun z => f z * euclidGrad W z c) μ ∧
      (∫ z, Bg.coordDeriv c f z ∂μ) = b * ∫ z, f z * euclidGrad W z c ∂μ

/-- P2:L2505, L3122–3125: existence and entry-local displacement of the minimizer.
Apply the finite symmetric matrix inverse to the Hessian integrated along a segment. -/
def EuclidMinimum.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ),
    EuclidPotential W γ → EuclidRange W B a M →
    ∃ zstar : EuclidCoords ι d,
      (∀ z, W zstar ≤ W z) ∧ (∀ z, W z ≤ W zstar → z = zstar) ∧
      euclidGrad W zstar = 0 ∧
      ∀ z x, ‖euclidSite (zstar - z) x‖ ≤
        ∑ y, euclidKernel γ a M x y * ‖euclidSite (euclidGrad W z) y‖

/-- The weighted square radius around any reference field, including an interpolation
reference which may not minimize W. -/
def euclidRadiusSq {ι : Type} [Fintype ι] {d : ℕ}
    (m : ι → ℝ) (z z0 : EuclidCoords ι d) : ℝ :=
  ∑ x, m x * ‖euclidSite (z - z0) x‖ ^ 2

/-- P2:L2542–2549, with D the bound for the residual gradient at the reference.
The constants are explicit also when D is nonzero. -/
def EuclidRadiusMoment.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M b : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ),
    0 < b → EuclidPotential W γ → EuclidRange W B a M →
    ∀ (y : ι) (z0 : EuclidCoords ι d) (D S : ℝ),
      0 ≤ D → (∀ x, ‖euclidSite (euclidGrad W z0) x‖ ≤ D) →
      let m := fun x => Real.exp (-euclidRate γ a M * dist x y)
      (∑ x, m x) ≤ S →
      let R := fun z => euclidRadiusSq m z z0
      let μ := euclidLaw b W
      ∀ k : ℕ, 0 < k →
        Integrable (fun z => R z ^ k) μ ∧
        (∫ z, R z ^ k ∂μ) ≤
          (4 / γ * (S * D ^ 2 / γ + ((d : ℝ) * S + 2 * k) / b)) *
            ∫ z, R z ^ (k - 1) ∂μ

/-- P2:L2550: a local Gaussian tail, also at an approximate minimizer. The
shifted radius bound is needed when the residual gradient is exponentially small. -/
def EuclidRadiusExponential.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    (d : ℕ) (γ a M b : ℝ) (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ),
    0 < b → EuclidPotential W γ → EuclidRange W B a M →
    ∀ (y : ι) (z0 : EuclidCoords ι d) (D S : ℝ),
      0 ≤ D → 1 ≤ S → (∀ x, ‖euclidSite (euclidGrad W z0) x‖ ≤ D) →
      let m := fun x => Real.exp (-euclidRate γ a M * dist x y)
      (∑ x, m x) ≤ S →
      let C := 4 / γ * (S * D ^ 2 / γ + ((d : ℝ) * S + 2) / b)
      let μ := euclidLaw b W
      Integrable (fun z => Real.exp (euclidRadiusSq m z z0 / (2 * C))) μ ∧
      (∫ z, Real.exp (euclidRadiusSq m z z0 / (2 * C)) ∂μ) ≤ 2 ∧
      ∀ u : ℝ, 0 ≤ u →
        μ {z | u < ‖euclidSite (z - z0) y‖} ≤
          ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * C)))

/-- P2:L2552–2557: a nonnegative convex site term f/b. The other penalty force
pairs nonnegatively with the radial displacement. On f≤2j the explicit site
profile controls the possibly negative derivative-test term. This estimate has
no dependence on the upper Hessian or on the smoothing index. -/
def EuclidPenaltyMoment.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d j : ℕ) (γ b A : ℝ)
    (W f G : EuclidCoords ι d → ℝ) (z0 : EuclidCoords ι d) (x : ι),
    0 < b → 0 ≤ A → EuclidPotential W γ →
    Bg.HasPolynomialJets f → Bg.HasPolynomialJets G →
    let R := fun z => ‖euclidSite (z-z0) x‖
    let dot := fun (F : EuclidCoords ι d → ℝ) z =>
      ∑ k, (z (x,k) - z0 (x,k)) * euclidGrad F z (x,k)
    (∀ z, 0 ≤ f z ∧ f z ≤ dot f z) →
    (∀ z, 0 ≤ dot (fun u => W u - b⁻¹*f u - G u) z) →
    (∀ z, f z ≤ 2*j → |dot f z| ≤ A * (1 + R z ^ 2)) →
    let μ := euclidLaw b W
    let L := fun z => (d : ℝ) + 1 + b * R z * ‖euclidSite (euclidGrad G z) x‖
    let C := ((2*j : ℕ) + 1 : ℝ)^(j+1) +
      2*j*((2*j : ℕ) + 1 : ℝ)^j*A*(1+∫ z, R z ^ 2 ∂μ)
    MemLp (fun z => 1 + f z) ((j+1 : ℕ) : ℝ≥0∞) μ ∧
    euclidLp μ ((j+1 : ℕ) : ℝ≥0) (fun z => 1 + f z) ≤
      2 * euclidLp μ ((j+1 : ℕ) : ℝ≥0) L + C ^ (1 / ((j+1 : ℕ) : ℝ))


/-- P2:L2708–2724, L3131–3133: exact polynomial integration by parts with a
quadratic reference. Take m=0 and b=1 in the scaled nearly Gaussian law.
The remainder is outside the inverse, so no perturbative contraction is needed. -/
def EuclidQuadraticIBP.Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (γ b : ℝ)
    (W F : EuclidCoords ι d → ℝ) (m : EuclidCoords ι d)
    (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    (R : EuclidCoords ι d → EuclidCoords ι d),
    0 < b → EuclidPotential W γ → Bg.HasPolynomialJets F → IsUnit A →
    (∀ e, Bg.HasPolynomialJets (fun z => R z e)) →
    (∀ z, euclidGrad W z = A *ᵥ (z-m) + R z) →
    let μ := euclidLaw b W
    ∀ c, (∫ z, (z c - m c) * F z ∂μ) =
      ∑ e, A⁻¹ c e * (b⁻¹ * (∫ z, euclidGrad F z e ∂μ) - ∫ z, R z e * F z ∂μ)


end

end SigmaModel
