module

public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Statements.Bg.Gauss2.PinnedGaussian
public import SigmaModel.Statements.Drift.Expansion

/-!
# x.s67.torus-integrals, l.drift.finite, u.s67.moments
L2181–2244 and L2458–2484. The integrated expansion in `DriftFinite` uses
the joint integral, as required by the corrected statement. Remainder constants in the asymptotic
relation may depend on the fixed side and both cutoffs.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

/-- x.s67.torus-integrals, L2193–2199 and L2458–2467. The cutoff is chosen
at a fixed side. The kinetic Fourier bound gives a positive pinned Hessian;
the unmasked polynomial series is summable by `CoefBound`. -/
def DriftTorusIntegrals.Stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (F : FormClass) (κ : Lattice → ℝ),
    IsForm F κ → ∀ (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (C : ℝ), CoefBound a σ C →
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
        let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
        (∃ χ, IsDriftCutoff U χ) ∧
        ∀ χ, IsDriftCutoff U χ →
          (∀ t : ℝ, Integrable (driftPartitionWeight U χ t) (productUnif (Site s s) n) ∧
            0 < driftPartition U χ t) ∧
          ∃ (c A B : ℝ), DriftExpansion (fun t => Real.log (driftPartition U χ t))
            (((n : ℝ) - 1) * ((s : ℝ) ^ 2 - 1) / 2) c A B

/-- l.drift.coefficients, L2501–2503. At level zero, folding the lattice Laplacian
gives the nearest-neighbour energy. The finite-torus Poincaré bound gives coercivity
for the constant cutoff, and the smooth extension is constant. This identifies the
partition function in DriftMicroscopicDensity with the zero-level partition function. -/
def DriftLevelZero.Stmt : Prop :=
  ∀ (n s : ℕ) [NeZero s], 2 ≤ n → 3 ≤ s →
    let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ laplaceForm 0
    (∀ q t, U q t = torusEnergy 1 q) ∧ IsDriftCutoff U (fun _ => 1)

/-- The l¹ norm of the coefficient family of a finite polynomial. -/
noncomputable def driftPolynomialNorm {X : Type} (p : MvPolynomial X ℝ) : ℝ :=
  ∑ a ∈ p.support, |p.coeff a|

/-- u.s67.moments, L2463–2470 and L2476–2484. The same estimates apply to
the Gaussian coefficients of R, S and the first normalized density term A.
The radial derivative is a polynomial in the same variables. Integrability
uses `Bg.Wick` and its moments up to the indicated finite degrees. -/
def DriftPinnedMoments.Stmt : Prop :=
  ∀ (d q : ℕ) (C₀ K : ℝ), 0 < C₀ → 0 ≤ K →
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ,
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
        ∀ (S : Matrix ({x : Site s s // x ≠ 0} × Fin d)
            ({x : Site s s // x ≠ 0} × Fin d) ℝ),
          S.PosSemidef → (∀ x, S x x ≤ C₀ * (s : ℝ) ^ 4) →
          ∀ (A R Q : MvPolynomial ({x : Site s s // x ≠ 0} × Fin d) ℝ) (δ : ℝ),
            0 ≤ δ → δ ≤ 1 →
            A.totalDegree ≤ q → R.totalDegree ≤ q → Q.totalDegree ≤ q →
            driftPolynomialNorm A ≤ K * (s : ℝ) ^ q →
            driftPolynomialNorm R + driftPolynomialNorm Q ≤ δ →
            let μ := Bg.gaussianCoords 0 S
            let h := fun z =>
              |R.eval z| * (1 + |A.eval z|) + (R.eval z) ^ 2 + |Q.eval z| +
                |∑ x, z x * (MvPolynomial.pderiv x R).eval z|
            Integrable h μ ∧ (∫ z, h z ∂μ) ≤ C * (s : ℝ) ^ a * δ

/-- l.drift.finite, L2204–2244 and L2472–2484. Compare the two
log partition functions after the integration, with the dilation
(t/r(t)). The two errors in the coefficients are uniform in the side
and cutoffs. The matched chart tensors give the nonconstant matching;
the determinant and Gaussian scalar cumulants give the area term.
The input jet bound shares the energy bound C₀. Axis symmetry and the leading
kernel identification come from `IsDriftMapTrajectory`. -/
def DriftFinite.Stmt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ φ, IsBump φ → ∀ F : FormClass,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (σ : ℕ → ℕ → ℝ) (C₀ A₀ : ℝ), 0 < C₀ → 0 < A₀ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ κ' : Lattice → ℝ) (a a' : PolyCoef) (T T' : DriftSeries d Lattice)
        (M : ℝ → DriftTensors d Lattice) (α ζ : ℝ),
        IsForm F κ → IsForm F κ' →
        (∀ x, κ (swapAxes x) = κ x) → T.K 0 = convKer κ →
        driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal C₀ →
        CoefBound a σ C₀ → CoefBound a' σ C₀ → |α| + |ζ| ≤ A₀ →
        IsDriftJetLocal h T → IsDriftJetLocal h T' →
        IsDriftEnergyJet Finset.univ κ a T → IsDriftEnergyJet Finset.univ κ' a' T' →
        (∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L (T.eval t) t (M t)) →
        DriftMapMatches M T' α ζ →
        ∃ ℓ f₁ f₂ : ℝ, ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let U := driftFormalEnergy (n := d + 1) (Periods.square (L * s) (L * s))
            Finset.univ κ a
          let U' := driftFormalEnergy (n := d + 1) (Periods.square s s) Finset.univ κ' a'
          ∀ χ χ', IsDriftCutoff U χ → IsDriftCutoff U' χ' →
            ∃ cₛ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ C * Real.exp (-c * s) ∧
              DriftExpansion (fun t => Real.log (driftPartition U χ t) -
                Real.log (driftPartition U' χ' (t / driftCoupling α ζ t)))
                ((s : ℝ) ^ 2 * ℓ) cₛ ((s : ℝ) ^ 2 * f₁ + e₁) ((s : ℝ) ^ 2 * f₂ + e₂)

/-- u.s67.moments, L2458–2470. Bound both log-partition coefficients
with a fixed power of the side. Gaussian integrability follows from
`DriftPinnedMoments`; coercivity uses the pinned kinetic form. -/
def DriftPartitionCoeffBounds.Stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (F : FormClass) (σ : ℕ → ℕ → ℝ) (K : ℝ),
    (∀ p ∈ polyOrders, 0 < σ p.1 p.2) → 0 ≤ K →
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ,
      ∀ (κ : Lattice → ℝ) (a : PolyCoef), IsForm F κ → CoefBound a σ K →
        ∀ (s : ℕ) [NeZero s], 3 ≤ s →
          let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
          ∀ χ, IsDriftCutoff U χ →
            ∃ (c A B : ℝ), DriftExpansion (fun t => Real.log (driftPartition U χ t))
              (((n : ℝ) - 1) * ((s : ℝ) ^ 2 - 1) / 2) c A B ∧
              |A| + |B| ≤ C * (s : ℝ) ^ q

end SigmaModel
