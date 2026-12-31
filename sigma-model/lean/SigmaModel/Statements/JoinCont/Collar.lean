module

public import SigmaModel.Statements.JoinCont.Ring
public import SigmaModel.Statements.JoinCont.Polar
public import SigmaModel.Statements.JoinCont.Variation

/-! # C2, P2:L4158–4219
Parameter choice, and the two parts of the repaired collar construction.
The smooth compression is obtained by convolution after fixing the walk endpoint.
-/

@[expose] public section

open scoped ContDiff

namespace SigmaModel

/-- A unit-disk cover with centres in the annulus (also for narrow annuli). -/
def JoinContAnnulusBound.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ R a b G : ℝ, 1 ≤ a → a < b → b < R → 1 ≤ G →
    ∀ v : JoinContField, JoinContRegular R v →
      (∀ z ∈ joinContAnnulus a b, joinContEnergy v (Metric.closedBall z 1) ≤ G) →
      joinContEnergy v (joinContAnnulus a b) ≤ C * G * b ^ 2

/-- The initial potential and collar budget for small excess. The tolerance
determines the radius before the fields or release size. B bounds the initial
energy of the plateau annulus; the band is chosen by C1. -/
def JoinContRingParameters.Stmt : Prop :=
  ∀ C G α a : ℝ, 1 ≤ C → 1 ≤ G → 0 < α → α ≤ 1 → 1 ≤ a →
    ∃ (b r B s A t : ℝ) (χ : E2 → ℝ),
      a < r ∧ Real.exp 1 * r < b ∧ 1 ≤ B ∧ 0 < s ∧ s < 1 / 16 ∧
      12 ≤ A ∧ 0 < t ∧ JoinContCutoff a r b χ ∧
      C * (s * B + (1 / A) ^ 2 / s) ≤ α / 8 ∧
      ∀ R : ℝ, b < R → ∀ v : JoinContField, JoinContRegular R v →
      (∀ z ∈ joinContAnnulus a b, joinContEnergy v (Metric.closedBall z 1) ≤ G) →
      ∀ c : Sph 3, ∀ ν : ℝ, 0 < ν → ν ≤ α / 4 →
      ∃ ρ, joinContBand ρ s ⊆ joinContAnnulus a b ∧
        Real.exp (ρ + 4 * s) < b ∧
        (∀ x ∈ closure (joinContBand ρ s), χ x = 1) ∧
        joinContPotential R α ν A ρ s B 0 c χ v v t ≤ 3 / 4

/-- Crude form fixes s and A independently of F. The release threshold exceeds
the total annular energy, so any supported deformation cannot release ν. -/
def JoinContCrudeParameters.Stmt : Prop :=
  ∀ C G a : ℝ, 1 ≤ C → 1 ≤ G → 1 ≤ a →
    ∃ (F ν B s A t : ℝ) (χ : E2 → ℝ),
      0 < F ∧ 0 < ν ∧ ν ≤ F / 4 ∧ 1 ≤ B ∧ 0 < s ∧ s < 1 / 16 ∧
      12 ≤ A ∧ 0 < t ∧ JoinContCutoff a (Real.exp 1 * a) (Real.exp 4 * a) χ ∧
      C * (s * B + (1 / A) ^ 2 / s) ≤ F / 8 ∧
      ∀ R : ℝ, Real.exp 4 * a < R → ∀ v : JoinContField, JoinContRegular R v →
      (∀ z ∈ joinContAnnulus a (Real.exp 4 * a),
        joinContEnergy v (Metric.closedBall z 1) ≤ G) →
      joinContEnergy v (joinContAnnulus a (Real.exp 4 * a)) < ν ∧
      ∀ c : Sph 3, ∃ ρ, joinContBand ρ s ⊆ joinContAnnulus a (Real.exp 4 * a) ∧
        Real.exp (ρ + 4 * s) < Real.exp 4 * a ∧
        (∀ x ∈ closure (joinContBand ρ s), χ x = 1) ∧
        joinContPotential R F ν A ρ s B 0 c χ v v t ≤ 3 / 4

/-- Referee C2, replacing the collar construction of P2:L4207–4219. The radial
compression is affine off its corners before smoothing and has a final plateau. -/
def JoinContRadialMap.Stmt : Prop :=
  ∀ s δ : ℝ, 0 < s → 0 < δ → δ ≤ s / 4 → ∃ φ : ℝ → ℝ → ℝ,
    (∀ u, φ 0 u = u) ∧ (∀ u, |u| ≤ s → φ 1 u = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (φ t) ∧ (∀ u, 7 / 2 * s ≤ |u| → φ t u = u) ∧
      (∀ u, 0 ≤ deriv (φ t) u ∧ deriv (φ t) u ≤ 3) ∧
      ∃ d ∈ Set.Icc (0 : ℝ) (2 * s), (∀ u, |u| ≤ d - δ → φ t u = 0) ∧
        ∀ u, d + δ ≤ |u| → 1 ≤ deriv (φ t) u) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (φ p.1) p.2) (Set.Icc 0 1 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ u,
      |φ t u - φ t' u| ≤ 8 * s * |t - t'|

/-- Referee C2. Compress the radial variable, with slope at most three before
mollification, until the band of half-width s is constant in the radial variable.
The small smoothing error is absorbed in the numerical constant. -/
def JoinContCompressCollar.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R ρ s B : ℝ,
    0 < s → s < 1 / 16 → 1 ≤ B → Real.exp (ρ + 4 * s) < R →
    ∀ v : JoinContField, JoinContRegular R v →
    joinTraceEnergy v ρ ≤ 256 * B →
    joinContEnergy v (joinContBand ρ s) ≤ 1024 * s * B →
    ∃ w p, JoinContHomotopy R (joinContBand ρ s)
      (joinContEnergy v (joinContDisk R) + C * s * B) v w p ∧
      ∀ u ∈ Set.Icc (ρ - s) (ρ + s), ∀ θ : ℝ,
        w (joinPolar u θ) = v (joinPolar ρ θ)

/-- Normalization on the compressed collar. The trace defect bounds the
supremum distance to c; the cutoff contribution is of order ε²/s. -/
def JoinContNormalizeCollar.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R ρ s B ε : ℝ,
    0 < s → s < 1 / 16 → 1 ≤ B → 0 < ε → ε ≤ 1 / 12 →
    Real.exp (ρ + 4 * s) < R →
    ∀ (w : JoinContField) (c : Sph 3), JoinContRegular R w →
    (∀ u ∈ Set.Icc (ρ - s) (ρ + s), ∀ θ : ℝ,
      w (joinPolar u θ) = w (joinPolar ρ θ)) →
    joinTraceDefect w c ρ 0 ≤ ε → joinTraceEnergy w ρ ≤ 256 * B →
    ∃ p v, JoinContHomotopy R (joinContBand ρ s)
      (joinContEnergy w (joinContDisk R) + C * (s * B + ε ^ 2 / s)) w v p ∧
      JoinContCollar v (Real.exp ρ) c

end SigmaModel
