module

public import SigmaModel.Defs.Del.Path
public import SigmaModel.Defs.Del.Slice
public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Statements.Prob.Disintegration
public import SigmaModel.Statements.Prob.Sphere

/-!
# l.del.balls, P2:L3915–3944, L4056–4058, L4529–4532
The measurable full-measure set of admissible pairs survives disintegration.
All estimates are uniform in the exterior and the position.

DelProductBalls is split into the reduction to a fixed exterior and the estimate on
one fibre; the assembly is delProductBalls_of.
-/

@[expose] public section

namespace SigmaModel

open Compact Grad Del Hist MeasureTheory
open scoped ENNReal ContDiff

/-- P2:L3927 and L3943. A path with strict reserves has an open
neighbourhood relative to the closed common-exterior relation.
The representative path is kept on the interior, the nearby common
exterior is attached, and short end arcs are added. This gives a
measurable carrier without a measurable path selection. -/
def DelBallPathEnvelope.Stmt : Prop :=
  ∀ (R : ℕ) [NeZero R], ∀ t : Tests, t.Valid →
    ∀ (P faces : Finset (Site R R)) (U : Spins R 3 → ℝ),
      ContinuousOn U (chart t.τ) →
    ∀ ψ, InsertionCutoff ψ → ∀ (D s : ℝ), 1 ≤ D → 1 ≤ s →
    100000*(D*s+1) < R →
    ∀ frame, Del.IsFrame frame →
    (∀ p ∈ faces, testSquare D s p ⊆ P) →
    ∀ (eps δ length : ℝ) (N : ℕ), 0 < eps → 0 < δ → 0 ≤ length →
    ∃ S : Set (Spins R 3 × Spins R 3), MeasurableSet S ∧
      (∀ q q', BallPath t P faces U ψ D s frame (eps/2) (2*δ) length N q q' →
        (q,q') ∈ S) ∧
      ∀ z ∈ S, BallPath t P faces U ψ D s frame eps δ (length+1) (N+2) z.1 z.2

/-- The same carrier argument for the microscopic joining paths. -/
def DelMicroscopicPathEnvelope.Stmt : Prop :=
  ∀ (R : ℕ) [NeZero R], ∀ (P : Finset (Site R R)) (eps length : ℝ),
    0 < eps → 0 ≤ length →
    ∃ S : Set (Spins R 3 × Spins R 3), MeasurableSet S ∧
      (∀ q q', JoinPath Finset.univ P q q' length
        (max (torusEnergy 1 q) (torusEnergy 1 q') + eps) → (q,q') ∈ S) ∧
      ∀ z ∈ S, JoinPath Finset.univ P z.1 z.2 (length+1)
        (max (torusEnergy 1 z.1) (torusEnergy 1 z.2) + 4*eps)

def DelProductBalls.Stmt : Prop :=
  ∀ t : Tests, t.Valid → ∀ (C rate : ℝ), 0 < C → 0 < rate →
    ∀ ψ, InsertionCutoff ψ → ∀ (D s : ℝ), 1 ≤ D → 1 ≤ s →
    ∀ frame, Del.IsFrame frame →
    ∀ (eps δ length : ℝ) (N radius : ℕ), 0 < eps → 0 < δ → 0 ≤ length →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    100000*(D*s+1) < R →
    ∀ (b : ℝ) (U : Spins R 3 → ℝ), 1 ≤ b →
      IsRegularEnergy t.τ C rate U →
      0 < compactZ t b U → IsProbabilityMeasure (compactLaw t b U) →
    ∀ (o : Site R R) (faces : Finset (Site R R)),
      (∀ p ∈ faces, testSquare D s p ⊆ ball o radius) →
    ∀ (pair : Measure (Spins R 3 × Spins R 3)),
      let μ := compactLaw t b U
      let P := ball o radius
      pair.map Prod.fst ≤ μ → pair.map Prod.snd ≤ μ →
      (∃ S : Set (Spins R 3 × Spins R 3), MeasurableSet S ∧
        (∀ᵐ z ∂pair, z ∈ S) ∧ ∀ z ∈ S,
          BallPath t P faces U ψ D s frame eps δ length N z.1 z.2) →
      ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) →
        pairCost f pair ≤ ENNReal.ofReal (B*Real.exp (7*eps*b)) *
          ((∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂μ) +
            ENNReal.ofReal (Real.exp (-4*Real.pi*b)) *
              insertionCostOn ψ D s frame (baseSite D s) μ f faces)

/-- P2:L3927–3932. It suffices to prove an estimate of the form of l.del.balls on
every fibre with fixed exterior. The measurable set S of pairs is carried along. -/
def DelSliceReduction.Stmt : Prop :=
  ∀ t : Tests, t.Valid → ∀ (C rate : ℝ), 0 < C → 0 < rate →
    ∀ ψ, InsertionCutoff ψ → ∀ (D s : ℝ), 1 ≤ D → 1 ≤ s →
    ∀ frame, Del.IsFrame frame →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    100000*(D*s+1) < R →
    ∀ (b : ℝ) (U : Spins R 3 → ℝ), 1 ≤ b →
      IsRegularEnergy t.τ C rate U →
      0 < compactZ t b U → IsProbabilityMeasure (compactLaw t b U) →
    ∀ (P faces : Finset (Site R R)), (∀ p ∈ faces, testSquare D s p ⊆ P) →
    ∀ (pair : Measure (Spins R 3 × Spins R 3)),
      pair.map Prod.fst ≤ compactLaw t b U → pair.map Prod.snd ≤ compactLaw t b U →
      (∀ᵐ z ∂pair, agreesOff P z.1 z.2) →
    ∀ S : Set (Spins R 3 × Spins R 3), MeasurableSet S → (∀ᵐ z ∂pair, z ∈ S) →
    ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) →
    ∀ B₁ B₂ : ℝ≥0∞,
      (∀ (e : Spins R 3) (ν : Measure (Spins R 3 × Spins R 3)),
        ν.map Prod.fst ≤ sliceLaw t b U P e → ν.map Prod.snd ≤ sliceLaw t b U P e →
        (∀ᵐ z ∂ν, z ∈ S ∧ agreesOff P e z.1 ∧ agreesOff P e z.2) →
        pairCost f ν ≤
          B₁ * (∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂sliceLaw t b U P e) +
          B₂ * insertionCostOn ψ D s frame (baseSite D s) (sliceLaw t b U P e) f faces) →
      pairCost f pair ≤
        B₁ * (∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂compactLaw t b U) +
        B₂ * insertionCostOn ψ D s frame (baseSite D s) (compactLaw t b U) f faces

/-- P2:L3934–3944. The ball estimate on one fibre: Poincaré on the balls about the
path points and summation along the path. The constant is uniform in the exterior. -/
def DelSliceBalls.Stmt : Prop :=
  ∀ t : Tests, t.Valid → ∀ (C rate : ℝ), 0 < C → 0 < rate →
    ∀ ψ, InsertionCutoff ψ → ∀ (D s : ℝ), 1 ≤ D → 1 ≤ s →
    ∀ frame, Del.IsFrame frame →
    ∀ (eps δ length : ℝ) (N radius : ℕ), 0 < eps → 0 < δ → 0 ≤ length →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    100000*(D*s+1) < R →
    ∀ (b : ℝ) (U : Spins R 3 → ℝ), 1 ≤ b →
      IsRegularEnergy t.τ C rate U →
      0 < compactZ t b U → IsProbabilityMeasure (compactLaw t b U) →
    ∀ (o : Site R R) (faces : Finset (Site R R)),
      (∀ p ∈ faces, testSquare D s p ⊆ ball o radius) →
    ∀ (e : Spins R 3) (ν : Measure (Spins R 3 × Spins R 3)),
      let μ := sliceLaw t b U (ball o radius) e
      let P := ball o radius
      ν.map Prod.fst ≤ μ → ν.map Prod.snd ≤ μ →
      (∀ᵐ z ∂ν, agreesOff P e z.1 ∧ agreesOff P e z.2) →
      (∀ᵐ z ∂ν, BallPath t P faces U ψ D s frame eps δ length N z.1 z.2) →
      ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) →
        pairCost f ν ≤ ENNReal.ofReal (B*Real.exp (7*eps*b)) *
          ((∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂μ) +
            ENNReal.ofReal (Real.exp (-4*Real.pi*b)) *
              insertionCostOn ψ D s frame (baseSite D s) μ f faces)

def DelMicroscopicBalls.Stmt : Prop :=
  ∀ (eps length : ℝ) (radius : ℕ), 0 < eps → 0 ≤ length →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ β : ℝ, 1 ≤ β → ∀ o : Site R R,
    ∀ (pair : Measure (Spins R 3 × Spins R 3)),
      let μ := torusLaw β R R 3
      let P := ball o radius
      pair.map Prod.fst ≤ μ → pair.map Prod.snd ≤ μ →
      (∃ S : Set (Spins R 3 × Spins R 3), MeasurableSet S ∧
        (∀ᵐ z ∂pair, z ∈ S) ∧ ∀ z ∈ S,
          JoinPath Finset.univ P z.1 z.2 length
            (max (torusEnergy 1 z.1) (torusEnergy 1 z.2) + 4*eps)) →
      ∀ f : Spins R 3 → ℂ, Measurable f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        pairCost f pair ≤ ENNReal.ofReal (B*Real.exp (7*eps*β)) *
          ∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂μ

end SigmaModel
