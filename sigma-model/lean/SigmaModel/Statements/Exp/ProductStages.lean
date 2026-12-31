module

public import SigmaModel.Statements.Exp.Product
public import SigmaModel.Statements.Exp.Local

/-!
# Stages of the output density identity (p.exp.product/identity, L1421–L1499)

Each Gaussian identity fixes the marks and the old cover. The last regrouping is finite.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Principal cap, first cutoff and far selector on a nonzero full profile (p.exp.product/identity,
L1313–L1317, L1494–L1499). Uses `SampledPaths` and `MeanError`. -/
def FullProfileSupport.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G'] (s : StepState n G G') (act : Finset (EdgeOf G))
        (A : G' → Option Lattice),
        s.B = Finset.univ → X.IsTested s Finset.univ →
        (∀ Y k, A Y = some k → k ∈ X.g.block) → X.allTests s act A ≠ 0 →
        (∀ x ∈ X.free s.B s.m, X.turnSq s.V s.q x < 1 ∧
          X.turnSq s.V s.q x < (2 * X.Kc * X.u) ^ 2 ∧
          X.cutA (X.turnSq s.V s.q x) = 1) ∧
        ∀ Y, ¬ X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) → A Y = none

/-- Unchanged free windows away from marks (p.exp.product/identity, L1425–L1427, L1499).
Use `WindowLocal` on the lifted full window. -/
def FreeReferenceWindows.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G'] (m : Finset (Mark G G')) (x : G),
        x ∈ X.free Finset.univ m → ¬ X.Near m 4 (X.T.sitePlace x) →
        X.nu Finset.univ m x = X.nuFree n (X.T.lift x)

/-- Extract the reference volume per output block (p.exp.product/identity, L1427–L1431).
Uses the block cardinality and the repetition of the reference window sum. -/
def VolumeBookkeeping.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G] [Fintype G'] (vol : 𝕜),
        NormedSpace.exp (X.volOut n vol * Fintype.card G') =
          NormedSpace.exp (vol * Fintype.card G) *
            (((gaussVol n X.b ^ Fintype.card G *
                Real.exp (∑ x : G, X.nuFree n (X.T.lift x)) *
                (outNorm n X.b)⁻¹ ^ Fintype.card G' : ℝ)) : 𝕜)


/-- Eligibility for the finite mark expansion (L1306–L1311, L1485–L1497).
The scale and kernel hypotheses supply the positive parameters and `DensityGuard`. -/
def ProductMarkReady.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X =>
      X.g.IsRegular Cl.A ∧ 0 < X.u ∧ 0 < X.u' ∧ 0 < X.W ∧
        DensityGuard X.S X.lvl X.sym X.b X.u X.poly

open Classical in
/-- Selections belonging to one pattern and one old cover (L1483–L1486). -/
noncomputable def StepOn.patternSelections {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] (X : StepOn 𝕜 n G G')
    (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G))) :
    Finset (Finset (StepLabel G G')) :=
  Finset.univ.filter fun C =>
    X.ValidSel C ∧ StepOn.patternOf C = m ∧ ∀ P J, .old P J ∈ C ↔ (P, J) ∈ Γ

open Classical in
/-- Before the finite opening, the integral in the full region (L1446–L1449, L1494–L1499). -/
noncomputable def StepOn.openedPatternIntegral {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] (X : StepOn 𝕜 n G G')
    (V : Config G' n) (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G))) : 𝕜 :=
  let B : Finset G' := Finset.univ
  ∑ σ : X.drawn B m → Option X.g.block,
    ∫ η, ∫ Z,
      let s : StepState n G G' := ⟨B, m, V, X.sample B m V η Z⟩
      ((X.marked s (Γ.biUnion Prod.snd) (X.choice B m σ) : ℝ) : 𝕜) *
        ((∏ α ∈ Γ, X.factor s (.old α.1 α.2)) * X.opened s)
      ∂X.noise n B m ∂productUnif (X.fixed B m) n

/-- The common scalar and kinetic factor of L1428–L1431. -/
noncomputable def StepOn.productPrefactor {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G'] (X : StepOn 𝕜 n G G')
    (vol : 𝕜) (V : Config G' n) : 𝕜 :=
  ((Real.exp (-X.b * X.T'.energy X.S (X.lvl + 1) X.u' V) : ℝ) : 𝕜) *
    NormedSpace.exp (X.volOut n vol * Fintype.card G')

open Classical in
/-- Reduce the physical draw sum to draws at the marks (L1441–L1444, L1494–L1497).
On any nonzero full profile the remaining selector is in its mean branch, by
`FullProfileSupport`. Restriction is a bijection on the surviving draw indices. -/
def PatternDrawReduction.Stmt : Prop :=
  FullProfileSupport.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G] [Fintype G'] vol V m (Γ : Finset (Finset G × Finset (EdgeOf G))),
        (∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) →
        (∑ σ : G' → Option X.g.block,
          X.patternInput vol V m Γ (fun Y => (σ Y).map Subtype.val)) =
            ∑ σ : X.drawn Finset.univ m → Option X.g.block,
              X.patternInput vol V m Γ (X.choice Finset.univ m σ)

/-- The physical test after dividing out the selected half squares (L1433, L1499). -/
noncomputable def StepOn.fixedPatternTest {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (X : StepOn 𝕜 n G G') (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice) (q : Config G n) : 𝕜 :=
  X.patternIntegrand vol V m Γ A q * (X.freeAffineFactor ⟨Finset.univ, m, V, q⟩)⁻¹

/-- The fixed-pattern test passed to the free-spin change of variables (L1433, L1494–L1499).
Uses the finite mark integrand, bounded half squares, and full-profile support. -/
def FixedPatternTestBound.Stmt : Prop :=
  InputDensityIntegrable.Stmt → FullProfileSupport.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G] [Fintype G'] vol V m (Γ : Finset (Finset G × Finset (EdgeOf G))) A,
        Γ ∈ X.patternCovers m →
        (∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) →
        (∀ Y k, A Y = some k → k ∈ X.g.block) →
        let Φ := X.fixedPatternTest vol V m Γ A
        Measurable Φ ∧ (∃ c, ∀ q, ‖Φ q‖ ≤ c) ∧
          ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free Finset.univ m, X.turnSq V q x < 1

open Classical in
/-- Pointwise comparison after changing variables (L1425–L1469, L1494–L1499).
The stationary, matrix, tail and Jacobian factors cancel using `ExponentIdentity` and
`CutoffsOne`. The first-cutoff support permits the replacements, and the reference windows
and volume give the normalization. This is an equality of integrands in the full region. -/
def PatternGaussianComparison.Stmt : Prop :=
  FullProfileSupport.Stmt → FreeReferenceWindows.Stmt → VolumeBookkeeping.Stmt →
  ExponentIdentity.Stmt → CutoffsOne.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G] [Fintype G'] vol V m (Γ : Finset (Finset G × Finset (EdgeOf G))),
        Γ ∈ X.patternCovers m →
        (∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) →
        ∀ (σ : X.drawn Finset.univ m → Option X.g.block) q,
          let B : Finset G' := Finset.univ
          let s : StepState n G G' := ⟨B, m, V, q⟩
          let A := X.choice B m σ
          X.freeVolume B m * X.freeNoiseIntegrand s (X.fixedPatternTest vol V m Γ A) =
            X.productPrefactor vol V *
              (((X.marked s (Γ.biUnion Prod.snd) A : ℝ) : 𝕜) *
                ((∏ α ∈ Γ, X.factor s (.old α.1 α.2)) * X.opened s))

open Classical in
/-- Change one pattern and old cover to window Gaussian noise and extract the scalar (L1494–L1499).
The fixed-pattern test is the physical test with the selected half squares divided out. Its
boundedness, measurability and cap support use `InputDensityIntegrable` and
`FullProfileSupport`. Compare the Gaussian integrand via the two exponent identities,
`CutoffsOne`, and the unchanged window diagonals. -/
def PatternGaussianIntegral.Stmt : Prop :=
  InputDensityIntegrable.Stmt → FullProfileSupport.Stmt → FreeReferenceWindows.Stmt →
  VolumeBookkeeping.Stmt → ExponentIdentity.Stmt → FreeIntegral.Stmt → CutoffsOne.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G] [Fintype G'] vol V m (Γ : Finset (Finset G × Finset (EdgeOf G))),
        Γ ∈ X.patternCovers m →
        (∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) →
        (∑ σ : X.drawn Finset.univ m → Option X.g.block,
          X.patternInput vol V m Γ (X.choice Finset.univ m σ)) =
            X.productPrefactor vol V * X.openedPatternIntegral V m Γ

open Classical in
/-- Open and integrate the optional factors with the marks and old cover held fixed
(L1446–L1469, L1483–L1487). `OpenedProduct` is pointwise and `IntegrandBounded` supplies
integrability for the finite sums. An old key with missing endpoints gives a zero product
by the incoming cover bound and an empty selection fiber. -/
def OpenedPatternIntegrals.Stmt : Prop :=
  OpenedProduct.Stmt → IntegrandBounded.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {_} _ {G G'} _ _ _ _ _ _ _ X =>
      ∀ [Fintype G] [Fintype G'] V m (Γ : Finset (Finset G × Finset (EdgeOf G))),
        0 < X.u' → Γ ∈ X.patternCovers m →
        (∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) →
        X.openedPatternIntegral V m Γ =
          ∑ C ∈ X.patternSelections m Γ, X.weightIn Finset.univ C V

open Classical in
/-- Finite regrouping by `patternOf` and the set of old labels (L1483–L1486).
Each valid selection has one pattern and cover. The global output test implies every graph test.
There are no measure-theoretic inputs. -/
def PatternRegroup.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] (X : StepOn 𝕜 n G G') (V : Config G' n)
    (w : Finset (StepLabel G G') → 𝕜),
    (∑ m : Finset (Mark G G'),
      if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖ then
        ∑ Γ ∈ X.patternCovers m, ∑ C ∈ X.patternSelections m Γ, w C
      else 0) =
    ∑ C ∈ (Finset.univ : Finset (Finset (StepLabel G G'))).filter (fun C =>
      X.selections.valid C ∧ X.selections.test X.T' X.u' V C ∧
        X.selections.outsOf C = Finset.univ.filter fun f => X.u' < ‖X.T'.diff V f‖), w C

end SigmaModel
