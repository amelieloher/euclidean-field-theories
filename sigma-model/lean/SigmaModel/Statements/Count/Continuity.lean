module

public import Mathlib.Analysis.Matrix.Normed
public import SigmaModel.Defs.Count.Update
public import SigmaModel.Statements.Exp.WeightContinuity
public import SigmaModel.Statements.Count.Common
public import SigmaModel.Statements.Bg.Polymer.TreeJoining

/-!
# p.count.rotation/continuity (L7055–L7059, L7060–L7092)

At fixed remaining depth, use the stronger input exponent for tails. On a finite
pattern, integrate with the physical spins in the measurable multiplier fixed.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace SigmaModel

/-- p.count.rotation/continuity, L7062. Truncate lists without forgetting the shared small
terms. Retaining every small key is sufficient: those keys are finite at a given anchor for
fixed period length. The load norm then bounds the discarded part, even when the load of a
small projection and the load of its lift differ. -/
def CountContinuityTruncate.Stmt : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G] (U : Periods G)
    (s : StepScales n) (i : ℕ) (sym : Finset (Bool × Bool × Bool)) (B w : ℝ),
    0 ≤ B → 4 ≤ w → U.Long w → 0 < s.δ i → 0 < s.ω i →
    ∀ (e : CountRemainder n G), e.Admitted U sym s i 8 64 B w →
    ∀ l : ℕ, ∃ e' : CountRemainder n G,
      e'.Admitted U sym s i 8 64 B w ∧
      (e - e').atLevel U s i 7 32 ≤ ENNReal.ofReal (B * Real.exp (-32 * (l : ℝ))) ∧
      (∀ o, {p : Finset Lattice × Finset (EdgeOf Lattice) |
        e'.bulkSmooth o p.1 p.2 ≠ 0}.Finite) ∧
      ∀ x, {p : Finset Lattice × Finset (EdgeOf Lattice) |
        x ∈ p.1 ∧ e'.bulkCover p.1 p.2 ≠ 0}.Finite

/-- p.count.rotation/continuity, L7064. A doubled absolute tuple majorant
gives a geometric tail in the number of items, counting repetitions. Apply it per anchor
to the joined sums of `Selections.smoothPart`. The same inequality applies to cover joins. -/
def CountContinuityJoinTail.Stmt : Prop :=
  ∀ {ι : Type} (items : ι → ℕ) (mass : ι → ℝ≥0∞) (B : ℝ≥0∞),
    (∑' t, (2 : ℝ≥0∞) ^ items t * mass t) ≤ B →
    ∀ A : ℕ, (∑' t, if A < items t then mass t else 0) ≤ ((2 : ℝ≥0∞) ^ A)⁻¹ * B

/-- p.count.rotation/continuity, L7066–L7071. Integrable absolute resolvent tails are
uniform in the bounded truncation parameters. `WindowBounds` provides the pointwise majorant
before either the walk order or the resolvent variable is truncated. -/
def CountContinuityWindowTail.Stmt : Prop :=
  ∀ (a : ℕ) (C q v₀ : ℝ), 0 ≤ C → 0 ≤ q → 0 ≤ v₀ →
    ∀ f : ℝ → ℂ, AEStronglyMeasurable f (volume.restrict (Set.Ioi v₀)) →
      (∀ v > v₀, ‖f v‖ ≤ C * q ^ (a + 1) / (1 + v) ^ (a + 2)) →
      IntegrableOn f (Set.Ioi v₀) ∧
      ‖∫ v in Set.Ioi v₀, f v‖ ≤ C * q ^ (a + 1) / ((a + 1) * (1 + v₀) ^ (a + 1))

/-- p.count.rotation/continuity, L7073–L7078. Finite window inverses and the logarithm of the
determinant are smooth on the common positive determinant domain. The spectrum bounds of
`WindowBounds` keep the window matrices in this domain when their entries vary. -/
def CountContinuityWindowJets.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    let U : Set (Matrix ι ι ℝ) := {A | 0 < A.det}
    ContDiffOn ℝ (⊤ : ℕ∞) (fun A : Matrix ι ι ℝ => A⁻¹) U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun A : Matrix ι ι ℝ => Real.log A.det) U

/-- p.count.rotation/continuity, L7080–L7092. Bound one derivative under
a joint marginal, with a fixed bounded measurable multiplier. The tail is in L¹
and applies to the densities and their derivatives, including the chart Jacobians. -/
def CountContinuityMarginal.Stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω), MeasurableSet S →
    ∀ (A f g : Ω → ℂ) (M a b C : ℝ),
      Measurable A → Integrable f μ → Integrable g μ →
      0 ≤ M → 0 ≤ a → 0 ≤ b → μ.real S ≤ C →
      (∀ x, ‖A x‖ ≤ M) →
      (∀ x ∈ S, ‖f x - g x‖ ≤ a) →
      μ S < ∞ → (∫ x in Sᶜ, ‖f x - g x‖ ∂μ) ≤ b →
      Integrable (fun x => A x * (f x - g x)) μ ∧
      ‖∫ x, A x * (f x - g x) ∂μ‖ ≤ M * (C * a + b)

/-- p.count.rotation/continuity, L7064–L7078. This packages the finite approximation argument:
the discarded tails are small uniformly in the varying input and both parameter values.
For the kept part one uses the bounded-pattern estimate, with `CountContinuityMarginal`
for the measurable factors and the eighth input derivative for changes of argument. -/
def CountContinuityApproximation.Stmt : Prop :=
  ∀ (E : Type) (ok : ℝ → E → Prop) (d : ℝ → E → ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ → E → ℝ,
      (∀ᶠ β in atTop, ∀ e, ok β e → d β e ≤ ε + a β e) ∧
      ∀ᶠ β in atTop, ∀ e, ok β e → a β e ≤ ε) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ β in atTop, ∀ e, ok β e → d β e ≤ ε

/-- The input and output coefficients of one restored step satisfy the literal density
identity and the normalized complex-disk bound. L6963, L6976 and L7030–L7033.
The strength stays away from zero for the negative powers at L7017. -/
def CountUpdate.IsRestored {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] (A : CountUpdate n G G') (X : StepData) (U : Periods G)
    (U' : Periods G') (a : PolyCoef) (s : StepScales n) (B w w' : ℝ) : Prop :=
  (∀ e : CountRemainder n G, e.Admitted U X.sym s X.lvl 7 32 (B + 2) w →
    let v := A X U U' e
    let f := U.densityForm X.S X.lvl X.sym X.b X.u X.poly (0 : ℂ) e.smooth e.cover
    X.b / 2 ≤ v.strength.re ∧ Integrable f (productUnif G n) ∧
    (e.IsReal → v.strength.im = 0 ∧ v.volume.im = 0 ∧ v.remainder.IsReal) ∧
    (∀ q, X.g.observe U U' X.b f q = v.density U' X a q) ∧
    v.remainder.Admitted U' X.sym s (X.lvl + 1) 7 64 (1 / 2) w') ∧
  ∀ e : CountRemainder n G, e.Admitted U X.sym s X.lvl 8 64 B w →
    (A X U U' e).remainder.Admitted U' X.sym s (X.lvl + 1) 8 64 1 w'

/-- Bounds and the density identity for one common rule at all positive levels. The
compatibility relation uses the input scale `L * w'` for short-support agreement. -/
def CountRestores {n : ℕ} (all : CountUpdateAll n) (T V : CountTower) (𝒞 : StepClass)
    (φ : ℝ → ℝ) (L : ℕ) (H P Dlog W Kc C₀ : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (U : Periods G) (U' : Periods G') (w w' : ℝ),
    Periods.IsCoarse (ordinaryGrid φ L) U U' → U.Long w → U'.Long w' → (L : ℝ) * w' ≤ w →
    C₀ * stepM n L H j ≤ w → C₀ * stepM n L H (j - 1) ≤ w' →
    ∀ i, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ Q : CountTower, Q = T ∨ Q = V →
        let X := Q.stepData 𝒞 s i b W Kc
        (all G G').IsRestored X U U' (Q.formal.poly (i + 1)) s 2 w w'

/-- The two-input form of the finite-depth stability estimate (L7094–L7099).
At fixed data the contraction costs one half of the input distance (L7030–L7040).
For the common other input use `WeightContinuity`, uniform truncation of the joins
and windows, and the restored affine and volume extractions (L7062–L7092).
The triangle inequality for the smooth jets uses differentiability of the outputs. -/
def CountAtFixedDepth {n : ℕ} (all : CountUpdateAll n) (T V : CountTower) (𝒞 : StepClass)
    (φ : ℝ → ℝ) (L : ℕ) (H P Dlog W Kc C₀ : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (U : Periods G) (U' : Periods G') (w w' : ℝ),
    Periods.IsCoarse (ordinaryGrid φ L) U U' → U.Long w → U'.Long w' → (L : ℝ) * w' ≤ w →
    C₀ * stepM n L H j ≤ w → C₀ * stepM n L H (j - 1) ≤ w' →
    ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ e e' : CountRemainder n G,
        e.Admitted U turnCodes s i 8 64 2 w → e'.Admitted U turnCodes s i 8 64 2 w →
        let X := T.stepData 𝒞 s i b W Kc
        let Y := V.stepData 𝒞 s i b W Kc
        ((all G G' X U U' e).remainder - (all G G' Y U U' e').remainder).atLevel
          U' s (i + 1) 7 32 ≤ ENNReal.ofReal (1 / 2) * (e - e').atLevel U s i 7 32 +
            ENNReal.ofReal ε

/-- Common profile and chart thresholds (L6859–L6889, L6976–L6988).
Here `Q` can quantify over all depths at once. The fixed power in `dOK` precedes `L`. -/
def CountThresholds (dOK : ℝ → ℝ → Prop) (Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ W : ℝ, W₀ ≤ W →
  ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ Kc : ℝ, K₀ ≤ Kc →
  ∃ C P₀ : ℝ, 3 ≤ C ∧ 1000 < P₀ ∧
  ∀ C' : ℝ, C ≤ C' → ∀ P Dlog : ℝ, P₀ ≤ P → dOK P Dlog →
  ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → Q W Kc C' P Dlog H

/-- The hypotheses which the three parts share: the class, `L`, two towers, thresholds. -/
abbrev CountContinuityConclusion := ∀ {n : ℕ} {e v : Amb n},
  IsFrame e v → CountTower → CountTower → StepClass → (ℝ → ℝ) → ℕ →
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop

/-- The class and shared thresholds for L6965–L7099. -/
def CountContinuityFrame (Q : CountContinuityConclusion) : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ φ, IsBump φ → ∀ 𝒞 : StepClass, 𝒞.IsValid →
    ∃ (L₀ : ℕ) (D₀ : ℝ), 0 < D₀ ∧ ∀ L ≥ L₀, 2 ≤ L → Even L →
    ∀ (T V : CountTower), T.IsRegular .plus φ n L 𝒞 → V.IsRegular .minus φ n L 𝒞 →
    ∀ (σ : ℕ → ℕ → ℝ) (a C ρ : ℝ), 0 < a → 0 < C → 0 < ρ → ρ < 1 →
    (∀ i, CoefBound (T.formal.poly i) σ C ∧ CoefBound (V.formal.poly i) σ C) →
    (∀ i, 0 < i → T.DiffLe V (ordinaryGrid φ L) i a (C * ρ ^ i) ∧
      CoefBound (T.formal.poly i - V.formal.poly i) σ (C * ρ ^ i)) →
    CountThresholds (fun P Dlog => D₀ * P + 2 < Dlog) fun W Kc C₀ P Dlog H =>
      ∀ (e v : Amb n) (h : IsFrame e v), Q h T V 𝒞 φ L H P Dlog W Kc C₀

/-- p.count.rotation/continuity (L7055–L7092). Choose the same rule for the density
identity and the fixed-depth estimate. The profile threshold precedes the chart threshold.
The disk radius in `CountRestores` uses the enlarged cover cap of `Restore` (L6976). -/
def CountRotationContinuity.Stmt : Prop :=
  CountContinuityFrame fun h T V 𝒞 φ L H P Dlog W Kc C₀ =>
    CountRestores (countRule h) T V 𝒞 φ L H P Dlog W Kc C₀ ∧
    CountAtFixedDepth (countRule h) T V 𝒞 φ L H P Dlog W Kc C₀

/-- An error bounded by the sum of two uniform approximation errors tends to zero,
as used when the truncations are removed at L7092. -/
theorem countContinuityApproximation : CountContinuityApproximation.Stmt := by
  intro E ok d h ε hε
  obtain ⟨a, h₁, h₂⟩ := h (ε / 2) (by positivity)
  filter_upwards [h₁, h₂] with β h₁ h₂ e he
  linarith [h₁ e he, h₂ e he]

end SigmaModel
