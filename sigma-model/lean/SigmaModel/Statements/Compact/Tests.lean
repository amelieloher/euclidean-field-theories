module

public import SigmaModel.Defs.Compact.Allocation
public import SigmaModel.Statements.Compact.Centres

/-!
# u.cpt.profile, u.cpt.truncation, u.cpt.noise-law, u.cpt.chord-transfer,
# l.cpt.tests/allocate, l.cpt.tests/margins, u.cpt.failure-trigger

P2:L891–905, L1095–1166, L1280–1290, L1471–1480, L1576–1582, L1627–1635.
Constants in the fine bond prediction term precede L. The omitted cutoff
identity is multiplicative and applies at zeros. No logarithm of a pass is used.
-/

@[expose] public section

open SigmaModel.Compact MeasureTheory
open scoped ContDiff

namespace SigmaModel

def CompactPenaltyProfile.Stmt : Prop :=
  ∀ f : PassProfile 1 2,
    let w := growth (fun u => 1 - f.f u)
    let B := penalty (fun u => 1 - f.f u)
    ∃ c C A cw : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < cw ∧
      ContDiff ℝ ∞ w ∧
      (∀ u ≥ 0, 1 ≤ w u ∧ w u ≤ C * (1 + u ^ (1 / 4 : ℝ)) ∧
        0 ≤ u * deriv w u ∧ u * deriv w u ≤ w u / 4) ∧
      (∀ u ≥ 2, w u = cw * u ^ (1 / 4 : ℝ)) ∧
      ∀ s : ℝ, 0 < s → ContDiff ℝ ∞ (B s) ∧
        (∀ t ≥ 0, 0 ≤ B s t ∧
          B s t ≤ C * s ^ (-1 / 4 : ℝ) * t ^ p ∧
          (t ≤ Real.sqrt (2 * s) → B s t = 0) ∧
          (A * Real.sqrt s ≤ t → c * s ^ (-1 / 4 : ℝ) * t ^ p ≤ B s t)) ∧
        (∀ u ≥ 0, let F := fun v : ℝ => v + B s (Real.sqrt (2 * v))
          0 ≤ u * deriv (deriv F) u ∧ u * deriv (deriv F) u ≤ deriv F u / 4)

def CompactTruncation.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : Tests, d.Valid →
    ∀ n R : ℕ, 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
    ∀ (q : Config (Site R R) n) x,
      0 ≤ weightedEnergy d.rate q x - d.Ezero q x ∧
      weightedEnergy d.rate q x - d.Ezero q x ≤
        C * (∑' j : ℕ, if d.rcut < j then (j + 1 : ℕ) *
          Real.exp (-d.rate * j) else 0) + C * d.rate⁻¹ ^ 2 * (2 * d.ε) ^ p

def Tests.TruncationSmall (d : Tests) (C : ℝ) : Prop :=
  C * (∑' j : ℕ, if d.rcut < j then (j + 1 : ℕ) *
    Real.exp (-d.rate * j) else 0) + C * d.rate⁻¹ ^ 2 * (2 * d.ε) ^ p < d.T / 100

def CompactCutoffSupport.Stmt : Prop :=
  ∀ d : Tests, d.Valid → ∀ n R : ℕ, 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
    ∀ q : Config (Site R R) n,
      (∀ x, 0 ≤ weightedEnergy d.rate q x - d.Ezero q x ∧
        weightedEnergy d.rate q x - d.Ezero q x < d.T / 100) →
      ((∏ x, d.χ q x) ≠ 0 → Ecut d.rate q < 3 * d.T) ∧
      ∀ x, d.χ q x < 1 → ∃ e : Bond R, bondDistance x e ≤ d.rcut ∧ d.ε < chord q e

/-- The reserved-bond bound before failure histories are introduced (P2:L1477–1480,
L1904–1908). All omitted sites must have their cutoff below one. -/
def CompactReservedBonds.Stmt : Prop :=
  ∀ d : Tests, d.Valid → (∀ t ≥ d.ε, 0 < d.B d.δ t) →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n R : ℕ, 3 ≤ n → 3 ≤ R → ∀ [NeZero R],
    ∀ (q : Config (Site R R) n) (D : Finset (Site R R)),
      (∀ x ∈ D, d.χ q x < 1) →
      let E := Finset.univ.filter fun e : Bond R => ∃ x ∈ D, bondDistance x e ≤ d.rcut
      (E.card : ℝ) ≤ C * D.card ∧
      ∀ b : ℝ, 0 < b →
        (∏ e ∈ E, Real.exp (-b * d.ζ * d.B d.δ (chord q e) / 4)) ≤
          Real.exp (-c * b * D.card)

/-- One-site noise normalizer, independent of the nonzero mean's direction.
The grid law is a product of these densities. -/
def CompactNoiseLaw.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Tests, d.Valid →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : ℝ, 1 ≤ b →
    let f := fun u v : Sph n => Real.exp (-b * (‖(v : Amb n) - (u : Amb n)‖ ^ 2 / 2 +
      d.ζ * d.B (d.h * d.δ) ‖(v : Amb n) - (u : Amb n)‖)) *
      d.noiseCut.f ‖(v : Amb n) - (u : Amb n)‖
    ∃ Z : ℝ, c * b ^ (-((n : ℝ) - 1) / 2) ≤ Z ∧
      Z ≤ C * b ^ (-((n : ℝ) - 1) / 2) ∧ 0 < Z ∧
      (∀ u, Integrable (f u) (sphUnif n) ∧ ∫ v, f u v ∂sphUnif n = Z) ∧
      ∀ (g : Grid) (φ : ℝ → ℝ) (q : Config g.X n), (∀ Y, g.mean φ q Y ≠ 0) →
        Measurable (g.noiseWeight φ d b q) ∧
        ∫ V, g.noiseWeight φ d b q V ∂productUnif g.Y n = Z ^ Fintype.card g.Y ∧
        IsProbabilityMeasure (g.noiseLaw φ d b q)

/-- P2:L1120–1129. The coarse chord coefficients have fixed finite range.
The first term of aCoeff uses constants independent of L. -/
def CompactChordTransfer.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar : ℝ, 0 < cstar → 0 < Cstar →
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
    ∀ L : ℕ, 10 ≤ L → ∀ D η : ℝ, 0 < D → 0 < η →
    ∃ c₂ C₂ τ₀ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ 0 < τ₀ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ j : ℕ,
    ∀ (g : Grid) (K : Matrix g.X g.X ℝ), g.Legal → g.L = L →
      g.PredictionBound φ K cstar Cstar → (∀ x, ∑ Y, g.P φ K x Y = 1) →
    ∀ S : Config g.Y n → Config g.X n, g.LocalCentres τ j S →
      (∀ V ∈ chart (4 * τ), ∀ x,
        ‖(S V x : Amb n) - g.T φ K V x‖ ≤
          D * (τ ^ 2 * g.majorant η V x + g.majorant η V x ^ 2)) →
    ∀ V ∈ chart (4 * τ), ∀ q : Config g.X n, (∀ Y, 1 / 2 < ‖g.mean φ q Y‖) →
    ∀ a : g.InputChord,
      g.inputChord φ q V a ≤
        (∑ e, g.aCoeff C₁ c₁ C₂ c₂ τ (10 * (j + 2)) a e * chord V e) +
          ∑ x, g.bCoeff φ C₂ a x * residualChord q (S V) x

/-- Algebraic allocation with literal coefficients. The two column-sum bounds
and incoming penalty domination together imply nonnegative tests. -/
def CompactAllocate.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (g : Grid) (φ : ℝ → ℝ) (d : Tests), d.Valid →
    ∀ (A : Allocation g) (q : Config g.X n) (V : Config g.Y n) (S : Config g.X n),
      A.Bounds → (∀ Y, g.mean φ q Y ≠ 0) → A.Dominates φ d q V S →
    ∀ b θ : ℝ, 0 < b → 1 / 2 ≤ θ → θ ≤ 2 →
      (∀ j, 0 ≤ A.pass φ d b θ q V S j ∧ A.pass φ d b θ q V S j ≤ 1) ∧
      ∀ (D : Finset g.Y) (F : Finset g.X),
        (∏ j : g.TestLabel, match j with
          | .inr (.inr (.inl Y)) => if Y ∈ D then 1 else A.pass φ d b θ q V S j
          | .inr (.inr (.inr x)) => if x ∈ F then 1 else A.pass φ d b θ q V S j
          | _ => A.pass φ d b θ q V S j) =
        Real.exp (-b * (θ * d.V V + d.Dres q S - d.V q - g.Nzero φ d q V)) *
          (∏ Y ∈ Finset.univ \ D, d.χ V Y) *
          ∏ x ∈ Finset.univ \ F, d.ξ (residualChord q S x)

/-- Column-sum construction from the estimates of P2:L1130–1143. -/
def CompactAllocationCoefficients.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ C₁ c₁ : ℝ, 0 < C₁ → 0 < c₁ →
    ∀ f : PassProfile 1 2, ∃ Cgrow : ℝ, 0 < Cgrow ∧
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ C₂ c₂ : ℝ, 0 < C₂ → 0 < c₂ →
    ∃ h₀ k₀ τ₀ : ℝ, 0 < h₀ ∧ 0 < k₀ ∧ 0 < τ₀ ∧
    ∀ d : Tests, d.Valid → d.penProfile = f →
      h₀ ≤ d.h → d.kpen ≤ k₀ → d.τ ≤ τ₀ →
    ∀ (g : Grid) (M : ℕ), g.Legal → g.L = L →
    let A := Allocation.literal g d Cgrow (g.aCoeff C₁ c₁ C₂ c₂ d.τ M) (g.bCoeff φ C₂)
    A.Bounds ∧
      ∀ n : ℕ, 3 ≤ n → ∀ (q : Config g.X n) (V : Config g.Y n) (S : Config g.X n),
        (∀ Y, g.mean φ q Y ≠ 0) →
        (∀ j, g.inputChord φ q V j ≤
          (∑ e, A.a j e * chord V e) + ∑ x, A.b j x * residualChord q S x) →
        A.Dominates φ d q V S

/-- P2:L1156–1164. The numerical smallness requirements of the margin transfer
are explicit, with the weighted energy estimate before the final T bounds. -/
def CompactTestMargins.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ C₁ c₁ : ℝ, 0 < C₁ → 0 < c₁ →
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ L : ℕ, 10 ≤ L → ∀ C₂ c₂ : ℝ, 0 < C₂ → 0 < c₂ →
    ∃ B₂ B₃ : ℝ, 0 < B₂ ∧ 0 < B₃ ∧
    ∀ d : Tests, d.Valid → d.rate < min c₁ c₂ / 2 →
      B₁ * (L : ℝ) ^ (-1 / 4 : ℝ) + B₂ * d.τ ^ p < 1 / 32 →
      B₃ * d.rate⁻¹ ^ 2 * d.σ ^ p < d.T / 4 →
      B₂ * ((8 * d.T) ^ (1 / p) + d.σ) < d.ν₀ / 2 →
      4 * d.ν₀ + B₂ * L * (8 * d.T) ^ (1 / p) < d.τ / 4 →
      4 * d.σ < d.τ / 8 →
    ∀ (g : Grid) (M : ℕ), g.Legal → g.L = L →
      (∀ e : Bond g.fine, ∑ f, g.aCoeff C₁ c₁ C₂ c₂ d.τ M (.inl e) f < 1 / 8) →
    ∀ V ∈ chart d.τ, ∀ (q S : Config g.X n),
      (∀ Y, 1 / 2 < ‖g.mean φ q Y‖) →
      (∀ x, residualChord q S x ≤ 2 * d.σ) →
      (∀ j : Bond g.fine, chord q j ≤
        (∑ e, g.aCoeff C₁ c₁ C₂ c₂ d.τ M (.inl j) e * chord V e) +
          ∑ x, g.bCoeff φ C₂ (.inl j) x * residualChord q S x) →
      (∀ Y : g.Y, g.noiseChord φ q V Y ≤
        (∑ e, g.aCoeff C₁ c₁ C₂ c₂ d.τ M (.inr Y) e * chord V e) +
          ∑ x, g.bCoeff φ C₂ (.inr Y) x * residualChord q S x) →
      q ∈ chart (d.τ / 4) ∧
      (∀ x, weightedEnergy d.rate q x ≤
        (B₁ * (L : ℝ) ^ (-1 / 4 : ℝ) + B₂ * d.τ ^ p) *
          weightedEnergy d.rate V (g.index x) + B₃ * d.rate⁻¹ ^ 2 * d.σ ^ p) ∧
      (Ecut d.rate V ≤ 8 * d.T →
        Ecut d.rate q < d.T / 2 ∧ ∀ Y, g.noiseChord φ q V Y < d.ν₀ / 2)

/-- The running domain has nonzero block means and small outgoing chords.
The estimates P2:L1162–1164 use the same fine-bond cutoff, including at zeros. -/
def CompactRunningMeans.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∃ C : ℝ, 0 < C ∧
    ∀ d : Tests, d.Valid → ∀ g : Grid, g.Legal →
      10 ≤ g.L → 4 * d.ν₀ + C * g.L * (8 * d.T) ^ (1 / p) < d.τ / 4 →
    ∀ n : ℕ, 3 ≤ n → ∀ (q : Config g.X n) (V : Config g.Y n),
      Ecut d.rate q ≤ 6 * d.T →
        (∀ Y, 3 / 4 < ‖g.mean φ q Y‖) ∧
        ((∀ Y, g.noiseChord φ q V Y ≤ 2 * d.ν₀) → V ∈ chart (d.τ / 4))

/-- Smoothness of the flat wall factor, including at its outer zero.
The chord penalty and truncated weighted sums are also smooth at zero
because the profiles vanish on a neighbourhood of zero. -/
def CompactTestSmoothness.Stmt : Prop :=
  ∀ d : Tests, d.Valid → ContDiff ℝ ∞ d.ξ ∧
    ∀ (R n : ℕ) [NeZero R], 3 ≤ R → 3 ≤ n →
      ContDiffOn ℝ ∞ (normalizedExtension (d.V : Config (Site R R) n → ℝ))
        (ambientChart Set.univ) ∧
      ∀ x, ContDiffOn ℝ ∞ (normalizedExtension (fun q : Config (Site R R) n => d.χ q x))
        (ambientChart Set.univ)

/-- P2:L1471–1475: a failed observation pass has a selecting fine or noise
chord in a fixed neighbourhood. The explicit smallness inequalities allow
δ to be chosen after all other local parameters. -/
def CompactFailureTrigger.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar : ℝ, 0 < cstar → 0 < Cstar →
    ∀ L : ℕ, 10 ≤ L → ∀ D η : ℝ, 0 < D → 0 < η →
    ∃ C : ℝ, 0 < C ∧ ∀ d : Tests, d.Valid →
      C * d.δ < min d.τ (min d.ε (min d.ν₀ d.σ)) →
      C * d.δ < min (Real.sqrt (2 * d.δ))
        (min (Real.sqrt (2 * d.kpen * d.δ)) (Real.sqrt (2 * d.h * d.δ))) →
    ∀ (g : Grid) (j₀ : ℕ) (K : Matrix g.X g.X ℝ),
      g.Legal → g.L = L → 100 * (j₀ + 1) ≤ g.coarse →
      g.PredictionBound φ K cstar Cstar → (∀ x, ∑ Y, g.P φ K x Y = 1) →
    ∀ S : Config g.Y n → Config g.X n, g.LocalCentres d.τ j₀ S →
      (∀ V ∈ chart (4 * d.τ), ∀ x,
        ‖(S V x : Amb n) - g.T φ K V x‖ ≤
          D * (d.τ ^ 2 * g.majorant η V x + g.majorant η V x ^ 2)) →
    ∀ (A : Allocation g), A.Bounds →
      (∀ j x, A.J j x ≠ 0 → A.b j x ≠ 0) →
      (∀ e x, A.b (.inl e) x ≠ 0 ↔ x = e.1 ∨ x = e.tip) →
      (∀ Y x, A.b (.inr Y) x ≠ 0 ↔ g.Q φ Y x ≠ 0) →
    ∀ (q : Config g.X n) (V : Config g.Y n),
      V ∈ chart (d.τ / 4) → (∀ Y, 3 / 4 < ‖g.mean φ q Y‖) →
    ∀ (b θ : ℝ) (j : g.TestLabel), 0 < b → 1 / 2 ≤ θ → θ ≤ 2 →
      let patch := g.testPatch A j₀ d.rcut j
      let near := fun Y => ∃ Z ∈ patch, siteDist Y Z ≤ 2
      (∀ e : Bond g.fine, near (g.index e.1) ∨ near (g.index e.tip) →
        chord q e < 2 * d.δ) →
      (∀ Y, near Y → g.noiseChord φ q V Y < 2 * d.δ) →
      A.pass φ d b θ q V (S V) j = 1

/-- The smooth local extension of P2:L1166 as one literal function, so that the extended
passes of two grids, or of two matched places, can be compared (P2:L1512, L1769). -/
def CompactPassExtension.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (g : Grid) (φ : ℝ → ℝ) (d : Tests),
    g.Legal → 10 ≤ g.L → IsBump φ → d.Valid →
    ∀ (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)),
    ∀ (j₀ M : ℕ), 100 * (M + j₀ + d.rcut + 1) ≤ g.coarse →
    ∀ (C C₁ c₁ C₂ c₂ : ℝ), 0 < C → 0 < C₁ → 0 < c₁ → 0 < C₂ → 0 < c₂ →
    let A := Allocation.literal g d C (g.aCoeff C₁ c₁ C₂ c₂ d.τ M) (g.bCoeff φ C₂)
    A.Bounds →
    ∀ S : Config g.Y n → Config g.X n, g.LocalCentres d.τ j₀ S →
    (∀ V ∈ chart (d.τ / 2), ∀ q : Config g.X n,
      (∀ Y, 1 / 2 < ‖g.mean φ q Y‖) → A.Dominates φ d q V (S V)) →
    ∀ b θ : ℝ, 0 < b → 1 / 2 ≤ θ → θ ≤ 2 →
    let pass := A.extendedPass φ d cτ cm (passRadius M j₀ d.rcut) b θ S
    (∀ j q V, 0 ≤ pass j q V ∧ pass j q V ≤ 1) ∧
    (∀ j, ContDiffOn ℝ ∞ (normalizedExtension
      (fun r : Config (g.X ⊕ g.Y) n =>
        pass j (fun x => r (.inl x)) (fun Y => r (.inr Y))))
      (ambientChart Set.univ)) ∧
    (∀ j q, ∀ V ∈ chart (d.τ / 4), (∀ Y, 3 / 4 < ‖g.mean φ q Y‖) →
      pass j q V = A.pass φ d b θ q V (S V) j) ∧
    (∀ j (a : Amb n ≃ₗᵢ[ℝ] Amb n) q V,
      pass j (rotConfig a q) (rotConfig a V) = pass j q V) ∧
    ∀ j q q' V V',
      let P := ball (g.testCentre j) (10 * (M + j₀ + d.rcut + 1))
      (∀ x, g.index x ∈ P → q x = q' x) →
      (∀ Y ∈ P, V Y = V' Y) → pass j q V = pass j q' V'

/-- P2:L1510, L1760 for the extended passes: derivatives through order nine cost at most
a fixed power of b, uniformly in the grid. -/
def CompactPassJets.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∀ d : Tests, d.Valid →
    ∀ (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)),
    ∀ (L j₀ M : ℕ), 10 ≤ L →
    ∀ (C C₁ c₁ C₂ c₂ η : ℝ) (Ader : ℕ → ℝ),
      0 < C → 0 < C₁ → 0 < c₁ → 0 < C₂ → 0 < c₂ → 0 < η →
    ∃ B : ℝ, 0 < B ∧ ∀ g : Grid, g.Legal → g.L = L →
      100 * (M + j₀ + d.rcut + 1) ≤ g.coarse →
    let A := Allocation.literal g d C (g.aCoeff C₁ c₁ C₂ c₂ d.τ M) (g.bCoeff φ C₂)
    A.Bounds →
    ∀ S : Config g.Y n → Config g.X n, g.LocalCentres d.τ j₀ S →
      (∀ m ≤ 9, g.CentreJetBound (4 * d.τ) (Ader m) η S m) →
    (∀ V ∈ chart (d.τ / 2), ∀ q : Config g.X n,
      (∀ Y, 1 / 2 < ‖g.mean φ q Y‖) → A.Dominates φ d q V (S V)) →
    ∀ b θ : ℝ, 1 ≤ b → 1 / 2 ≤ θ → θ ≤ 2 →
    ∀ (j : g.TestLabel) (r : Config (g.X ⊕ g.Y) n) (m : ℕ), 1 ≤ m → m ≤ 9 →
    ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
      |jet (fun r : Config (g.X ⊕ g.Y) n =>
        A.extendedPass φ d cτ cm (passRadius M j₀ d.rcut) b θ S j
          (fun x => r (.inl x)) (fun Y => r (.inr Y))) r I v| ≤ B * b ^ m

/-- On the residual support the block means stay away from zero even without
the noise margin, by comparing each spin with its block observation.
This supplies the domain needed for P2:L1120 and L1876. -/
def CompactResidualMeans.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ cstar Cstar : ℝ, 0 < cstar → 0 < Cstar →
    ∀ L : ℕ, 10 ≤ L → ∀ D η : ℝ, 0 < D → 0 < η →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ τ σ : ℝ, 0 < τ → τ ≤ τ₀ → 0 < σ → 16 * σ ≤ τ →
    ∀ (g : Grid) (K : Matrix g.X g.X ℝ), g.Legal → g.L = L →
      g.PredictionBound φ K cstar Cstar → (∀ x, ∑ Y, g.P φ K x Y = 1) →
    ∀ S : Config g.Y n → Config g.X n,
      (∀ V ∈ chart (4 * τ), ∀ x,
        ‖(S V x : Amb n) - g.T φ K V x‖ ≤
          D * (τ ^ 2 * g.majorant η V x + g.majorant η V x ^ 2)) →
    ∀ V ∈ chart τ, ∀ q : Config g.X n,
      (∀ x, residualChord q (S V) x ≤ 2 * σ) →
      ∀ Y, 3 / 4 < ‖g.mean φ q Y‖

/-- P2:L1463–1469: the weighted energy cutoff with slack for all chords up to a₃/K',
hence also on the support of the terminal tests. -/
def CompactTerminalMargins.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : Tests), d.Valid →
    ∀ a₂ a₃ : ℝ, 8 < a₂ → 3 * a₂ ≤ a₃ →
      C * d.rate⁻¹ ^ 2 * (a₃ / d.mesh) ^ p < d.T / 2 →
    ∀ (R n : ℕ) [NeZero R], 3 ≤ R → 3 ≤ n → ∀ q : Config (Site R R) n,
      ((∀ e : Bond R, chord q e ≤ a₃ / d.mesh) →
        Ecut d.rate q < d.T / 2 ∧ ∀ x, d.χ q x = 1) ∧
      ∀ f : PassProfile 1 2, (∀ e : Bond R, 0 < terminalPass d.mesh 8 a₂ f q e) →
        (∀ e : Bond R, chord q e < a₃ / d.mesh) ∧
        Ecut d.rate q < d.T / 2 ∧ ∀ x, d.χ q x = 1

end SigmaModel
