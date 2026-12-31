module

public import SigmaModel.Statements.Step.RestoreParts
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Named open inputs to the mask-change estimates (L2073, L2090, L2116–L2135). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {n : ℕ} {Cl : StepClass}

@[expose] def RawInput {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (s : ℝ) (r : ℕ) (X : StepOn 𝕜 n G G') : Prop :=
  X.smoothOut.IsRegular X.T' r X.M' X.u' s (X.eps ^ (1 / 4 : ℝ)) ∧
  ∀ Y P E, X.smoothOut Y P E ≠ 0 → ∀ μ, (Y, μ) ∈ E ∧ (Y-X.T'.step μ, μ) ∈ E

@[expose] def ErrorInput {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (Cs s : ℝ) (m : ℕ) (K : ℝ) (r : ℕ) (δ : ℝ) (X₀ : StepData) (D : BulkPart 𝕜 n)
    (X : StepOn 𝕜 n G G') : Prop :=
  ∀ (e v : Amb n) (h : IsFrame e v),
    let N := (X₀.restoration D h).nominal (X₀.drop n) (X₀.increment n)
    ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe X.T' r X₀.M' X₀.u' s
      (Cs / (X₀.g.side : ℝ)^2 * δ + K * X₀.eps^6 * X₀.big^m)

@[expose] def ShiftInput {𝕜 : Type} [RCLike 𝕜]
    (C s K : ℝ) (r : ℕ) (X₀ : StepData) (D : BulkPart 𝕜 n) : Prop :=
  |X₀.increment n| ≤ K ∧
    ∀ (e v : Amb n) (h : IsFrame e v) (R₀ : ℝ), 0 ≤ R₀ → R₀ ≤ 1 →
      let R := X₀.restoration D h
      let N := R.nominal (X₀.drop n) (X₀.increment n)
      ((R.raw - N).gather Periods.plane X₀.M').NormLe Periods.plane r X₀.M' X₀.u' s R₀ →
        X₀.u'^2 * ‖R.shift - (X₀.increment n : 𝕜)‖ ≤ C * R₀

@[expose] def EnergyInput {𝕜 : Type} [RCLike 𝕜] (C s : ℝ) (X₀ : StepData)
    (D : BulkPart 𝕜 n) : Prop :=
  ∀ (e v : Amb n) (h : IsFrame e v),
    let R := X₀.restoration D h
    R.energyRaw.IsLocal Periods.plane 8 X₀.u' ∧
      R.energyRaw.NormLe Periods.plane 8 X₀.M' X₀.u' s (C * X₀.u'^2)

@[expose] def PolyInput {𝕜 : Type} [RCLike 𝕜] (s : ℝ) (m : ℕ) (K : ℝ) (X₀ : StepData)
    (D : BulkPart 𝕜 n) : Prop :=
  ∀ (e v : Amb n) (h : IsFrame e v) (B : 𝕜), ‖B - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
    ((X₀.restoration D h).polyRaw B).NormLe Periods.plane 8 X₀.M' X₀.u' s
      (K * X₀.eps^2 * X₀.big^m)

/-- Geometry and the actual weighted rows of the next energy. -/
structure KineticInput (Cl : StepClass) (X : StepData) : Prop where
  c₀ : X.S.c₀ = Cl.c₀
  d : X.S.dStar = Cl.d
  radius : X.S.rStar = Cl.R
  rows : ∀ (e : EdgeOf Lattice) (S : Finset (EdgeOf Lattice)),
    ∑ f ∈ S, Real.exp (Cl.c * euclNorm (e.1-f.1)) *
      |X.S.edge (X.lvl+1) (toPlane (f.1-e.1)) e.2 f.2| ≤ Cl.B

/-- The open input estimates with common uniform step constants. -/
structure Inputs {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (Cl : StepClass) (Cs C₁ Ce s : ℝ) (m : ℕ) (K : ℝ) (r : ℕ) (δ : ℝ)
    (X₀ : StepData) (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G') : Prop where
  raw : RawInput s r X
  error : ErrorInput Cs s m K r δ X₀ D X
  shift : ShiftInput C₁ s K r X₀ D
  energy : EnergyInput Ce s X₀ D
  poly : PolyInput s m K X₀ D
  kinetic : KineticInput Cl X₀

end SigmaModel.ChangeBudget
