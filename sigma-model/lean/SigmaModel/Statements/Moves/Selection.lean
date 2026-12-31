module

public import SigmaModel.Defs.Moves.Selection
public import SigmaModel.Statements.Compact.Tests

/-!
# b.cpt.projected-flow, u.cpt.trace, u.cpt.ordinary-flow, u.cpt.mass-square,
# u.cpt.mass-flow (P2:L1541–1649)

The initial case includes n=3. The subsequent flow estimates are for n≥4.
-/

@[expose] public section

open SigmaModel.Compact MeasureTheory
namespace SigmaModel

/-- Explicit projected sphere flow, including the antipodal inputs. -/
def CompactProjectedFlow.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ η t : ℝ, ∀ z : Sph n,
    ∃ f : Sph n ≃ Sph n,
      (∀ q, (f q : Amb n) = projectedFlow η t z q) ∧
      (∀ q, (f.symm q : Amb n) = projectedFlow η (-t) z q) ∧
      ∀ q, HasDerivAt (fun u => projectedFlow η u z q)
        (η • ((z : Amb n) - inner ℝ (z : Amb n) (f q : Amb n) • (f q : Amb n))) t

/-- The loss from the spatial cutoff and the negative quadratic/remainder
trace. P2:L1543–1585. The penalty can be nonsmall at fixed δ. -/
def CompactSpinTrace.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ C c cstar Cstar csp : ℝ,
    0 < C → 0 < c → 0 < cstar → 0 < Cstar → 0 < csp →
    ∀ π : PassProfile 1 2, ∃ ζ₀ τ₀ a : ℝ,
      0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < a ∧
    ∀ d : Tests, d.Valid → d.penProfile = π → d.ζ ≤ ζ₀ → d.τ ≤ τ₀ →
    ∃ D : ℝ, 0 < D ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (U : Config (Site R R) n → ℝ) (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy d.τ C c U →
      IsScalarHessian U K → IsQuadratic cstar Cstar csp K →
    ∀ q ∈ chart (d.τ / 8), ∀ η : Site R R → ℝ,
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      flowTrace η (spinEnergy d U) q ≤ -a * cutoffPower η q + D * dirichlet η

/-- The selected chord trace is negative at initial steps even in n=3.
The logarithmic cutoff radius is chosen after the chord threshold. -/
def CompactInitialTrace.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (k : ℕ) (a : ℝ), 2 ≤ k ∧ 0 < a ∧
    ∀ (R : ℕ) [NeZero R], 100 * (k + 1) ≤ R →
    ∀ (e : Bond R) (q : Config (Site R R) n), δ ≤ chord q e →
      let η := logMoveCutoff e.1 k
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ η e.1 = 1 ∧ η e.tip = 1 ∧
      (∀ x ∉ ball e.1 k, η x = 0) ∧
      flowTrace η (torusEnergy 1) q ≤ -a

/-- A curvature cap of positive probability with the downhill half selected
by the slope. The quadratic form is on the ambient directions. P2:L1592. -/
def CompactDescendingCaps.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (M h₀ : ℝ), 0 < h₀ → 0 < M →
    ∃ a : ℝ, 0 < a ∧
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n),
      A.transpose = A → (∀ z : Sph n, |∑ i, ∑ j,
        (z : Amb n) i * A i j * (z : Amb n) j| ≤ M) →
      (∑ i, A i i) ≤ -5 * n * h₀ →
      let good : Set (Sph n) := {z |
        inner ℝ v (z : Amb n) ≤ 0 ∧
        (∑ i, ∑ j, (z : Amb n) i * A i j * (z : Amb n) j) ≤ -4 * h₀}
      MeasurableSet good ∧ ENNReal.ofReal a ≤ sphUnif n good

/-- Doubling a local square mass until the ratio is bounded. All radii are
chosen before the period. P2:L1606–1616. -/
def CompactMassSquare.Stmt : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, 0 < N ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∃ K : ℕ, 0 < K ∧
    ∀ ω : ℝ, 0 < ω → let l := ⌊θ / ω⌋₊
    2 ≤ l → ∀ T : ℝ, 0 < T →
    ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 100 * (K + 1) * (l + 1) ≤ R →
    ∀ (q : Config (Site R R) n) (x : Site R R),
      3 * T < weightedEnergy ω q x → Ecut ω q ≤ 6 * T →
      ∃ y ∈ ball x (K * l),
        a * θ ^ 2 * T ≤ squarePower q y l ∧
        squarePower q y (4 * l) ≤ 2 * N * squarePower q y l

/-- A finite changed-bond test implies decrease at every site, including far
sites, with no global spin test in the rule. P2:L1645–1648. -/
def CompactPowerCertificate.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ R →
    ∀ (rate : ℝ) (k : ℕ), 0 ≤ rate →
    ∀ (q q' : Config (Site R R) n) (P : Finset (Site R R)) (y : Site R R),
      (∀ z ∉ P, q z = q' z) →
      (∀ e : Bond R, e.1 ∈ P ∨ e.tip ∈ P → bondDistance y e ≤ k ∧
        siteDist y e.1 ≤ k ∧ siteDist y e.tip ≤ k) →
      decreasesCertificate rate k P q q' →
      ∀ x, weightedEnergy rate q' x ≤ weightedEnergy rate q x

/-- Normalized positive weights and the extended pass at every state.
P2:L1752–1758. Quantitative smoothness is proved for the actual local weights. -/
def CompactMarkNormalization.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν],
    ∀ (w : Ω → ℝ) (M : ℝ → ℝ), Integrable w ν →
      (∀ mark, 0 ≤ w mark) →
      ∀ (a mmin : ℝ), 0 ≤ a → a ≤ 1 → 0 < mmin →
      let m := ∫ mark, w mark ∂ν
      max m (mmin / 2) ≤ M m → (mmin ≤ m → M m = m) →
      let f := fun mark => (1 - a) * w mark / M m
      (∀ mark, 0 ≤ f mark) ∧ Integrable f ν ∧
      0 ≤ 1 - (∫ mark, f mark ∂ν) ∧ 1 - (∫ mark, f mark ∂ν) ≤ 1 ∧
      (a = 1 ∨ mmin ≤ m → 1 - (∫ mark, f mark ∂ν) = a) ∧
      ∀ mark, f mark ≤ 2 * w mark / mmin

end SigmaModel
