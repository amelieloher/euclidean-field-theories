module

public import SigmaModel.Defs.Exp.Chart
public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Statements.Exp.Main

/-!
# The identity of the output density (paper, L1419-L1499)

The parts of p.exp.product/identity. On a finite torus with region `B = Λ'`: `MarkExpansion`
(patterns, old labels, choices), `ExponentIdentity` (the exponents at one configuration),
`FreeIntegral` (the Gaussian integral over the free spins), `OpenedProduct` (the finite expansion).
`ProductIdentity` follows with Fubini's theorem and `RegionFree`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

open Classical in
/-- The old covers allowed for a fixed pattern (p.exp.product/identity, L1485–L1497). -/
noncomputable def StepOn.patternCovers {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] (_ : StepOn 𝕜 n G G')
    (m : Finset (Mark G G')) : Finset (Finset (Finset G × Finset (EdgeOf G))) :=
  Finset.univ.filter fun Γ =>
    IsSignedCover (Γ.biUnion Prod.snd) Γ ∧ ∀ e ∈ Γ.biUnion Prod.snd, Sum.inl e ∈ m

open Classical in
/-- The physical integrand for one pattern, old cover and draw (L1481–L1497). -/
noncomputable def StepOn.patternIntegrand {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (X : StepOn 𝕜 n G G') (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice) (q : Config G n) : 𝕜 :=
  let s : StepState n G G' := ⟨Finset.univ, m, V, q⟩
  ((X.allTests s (Γ.biUnion Prod.snd) A *
      Real.exp (-X.b * X.T.energy X.S X.lvl X.u q -
        X.T.polySum X.sym X.poly X.b X.u q -
        X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) : ℝ) : 𝕜) *
    NormedSpace.exp (vol * Fintype.card G -
      ∑ o, ∑ P, ∑ E, if X.T.Short X.u E q then X.F o P E q else 0) *
    (∏ α ∈ Γ, X.K α.1 α.2 q) * ((((outNorm n X.b)⁻¹ : ℝ) : 𝕜)) ^ Fintype.card G'

/-- The physical integral for one pattern, old cover and draw (L1481–L1497). -/
noncomputable def StepOn.patternInput {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (X : StepOn 𝕜 n G G') (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice) : 𝕜 :=
  ∫ q, X.patternIntegrand vol V m Γ A q ∂productUnif G n

open Classical in
/-- **The sum over patterns** (L1489-L1493 and x.s45.factors, L1445): the observation is the sum
over the choices `σ` of the auxiliary draws, the marks `m` with output marks `D_{u'}(V)`, the
declared active bonds and their old covers. For unmarked bonds `r_e ≤ u/2`, so the declared bonds
are exactly `D_u(q)`. The integrands are bounded and measurable, since the input families are. It
holds without any largeness; `outNorm` is the normaliser of the output kernel at every unit vector.
-/
def MarkExpansion.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G]
    [Fintype G'] (X : StepOn 𝕜 n G G') (A : ℕ → ℝ) (r : ℕ) (K δ κ : ℝ), 2 ≤ n → X.g.IsRegular A →
      0 < X.u →
      0 < X.W → DensityGuard X.S X.lvl X.sym X.b X.u X.poly → X.IsRegular r K δ κ true →
      ∀ (vol : 𝕜) (V : Config G' n),
        X.g.observe X.T X.T' X.b
            (X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K) V =
          ∑ σ : G' → Option X.g.block, ∑ m : Finset (Mark G G'),
            if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖ then
              ∑ Γ ∈ X.patternCovers m, X.patternInput vol V m Γ (fun Y => (σ Y).map Subtype.val)
            else 0

/-- The conditions under which the exponents of a pattern may be replaced (L1489-L1491): the region
is the whole torus, the marked output bonds are the long ones, all tests are nonzero, and the first
chart cutoffs do not vanish. -/
structure StepOn.IsActive {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] [Fintype G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) : Prop where
  /-- the whole torus -/
  region : s.B = Finset.univ
  /-- the output marks -/
  outs : X.IsTested s Finset.univ
  /-- the choices are sites of the block -/
  choice : ∀ Y k, A Y = some k → k ∈ X.g.block
  /-- the profiles -/
  tests : X.allTests s act A ≠ 0
  /-- the chart cutoffs -/
  chart : ∀ x ∈ X.free s.B s.m, X.turnSq s.V s.q x < (2 * X.Kc * X.u) ^ 2

/-- The input to the product identity is integrable (p.exp.product/identity,
L1306–L1311, L1481–L1499, E1 and E3). The kinetic rows and polynomial series have absolute
coefficient bounds, the graph masks restrict the smooth entries to their charts, and the
incoming signed weights are measurable and bounded. The reference area law has finite mass. -/
def InputDensityIntegrable.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G _} _ _ _ _ _ _ _ X => ∀ [Fintype G] (vol : 𝕜),
      Integrable (X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K) (productUnif G n)

/-- Kinetic and polynomial exponent identity at one configuration (p.exp.product/identity,
L1433–L1467, L1494–L1499). Uses `EnergyIdentity` and `MeanError`. The stationary
squares and Jacobians outside the assigned ranges are restored on the right. -/
def KineticExponentIdentity.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ _ _ _ X => ∀ [Fintype G] [Fintype G']
      (s : StepState n G G') (act : Finset (EdgeOf G)) (A : G' → Option Lattice),
      X.IsActive s act A →
        ((-X.b * X.T.energy X.S X.lvl X.u s.q - X.T.polySum X.sym X.poly X.b X.u s.q -
            X.b / 2 * ∑ Y, ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ^ 2 : ℝ) : 𝕜) =
          ((-X.b * X.T'.energy X.S (X.lvl + 1) X.u' s.V - X.b * X.assigned s A -
            X.b / 2 * ∑ h ∈ X.rows s.B s.m,
              (‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2 - ‖X.resid s h‖ ^ 2) +
            ∑ x ∈ X.free s.B s.m, X.beyond s.m 14 (X.T.sitePlace x)
              (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x))) : ℝ) : 𝕜) +
          X.total s {.loc, .tail, .poly 0, .poly 1}

/-- The incoming smooth exponent at one configuration (p.exp.product/identity, L1467–L1468,
L1494–L1497). The individual old masks equal their replacements wherever the active chart
and profile product survives. -/
def SmoothExponentIdentity.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ _ _ _ X => ∀ [Fintype G] [Fintype G']
      (s : StepState n G G') (act : Finset (EdgeOf G)) (A : G' → Option Lattice),
      X.IsActive s act A →
        -(∑ o, ∑ P, ∑ E, by
            classical exact if X.T.Short X.u E s.q then X.F o P E s.q else 0) = X.total s {.smooth}

/-- Both parts of the exponent identity of p.exp.product (L1433–L1467, L1494–L1499). -/
def ExponentIdentity.Stmt : Prop :=
  KineticExponentIdentity.Stmt ∧ SmoothExponentIdentity.Stmt

theorem exponentIdentity (hK : KineticExponentIdentity.Stmt) (hF : SmoothExponentIdentity.Stmt) :
    ExponentIdentity.Stmt :=
  ⟨hK, hF⟩

/-- Selected affine Gaussian factor (L1433 and L1499). -/
noncomputable def StepOn.freeAffineFactor {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G') : 𝕜 :=
  ((Real.exp (-(X.b / 2) * ∑ h ∈ X.rows s.B s.m,
    ‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2) : ℝ) : 𝕜)

/-- The selected free-site normalization (L1424–L1425). -/
noncomputable def StepOn.freeVolume {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) : 𝕜 :=
  ((gaussVol n X.b ^ (X.free B m).card * Real.exp (∑ x ∈ X.free B m, X.nu B m x) : ℝ) : 𝕜)

/-- Test and correction factors after changing to the window Gaussian (L1457–L1463, L1499). -/
noncomputable def StepOn.freeNoiseIntegrand {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G'] (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (Φ : Config G n → 𝕜) : 𝕜 :=
  Φ s.q * ((Real.exp (-(X.b / 2) * ∑ h ∈ X.rows s.B s.m, ‖X.resid s h‖ ^ 2) *
    ∏ x ∈ X.free s.B s.m, (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹ : ℝ) : 𝕜) *
    NormedSpace.exp (X.total s {.mat 0, .mat 1, .mat 2, .res})

/-- Common test and the three integrals in p.exp.product/identity (L1421–L1431, L1494–L1499).
The test vanishes off the principal cap. `FreeChartIntegral` changes area coordinates and
`FreeGaussianIntegral` changes to window Gaussian noise. -/
def FreeIntegralEstimate
    (P : ∀ {𝕜 : Type} [RCLike 𝕜], 𝕜 → 𝕜 → 𝕜 → Prop) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ _ _ _ X => ∀ [Fintype G] [Fintype G']
      (m : Finset (Mark G G')) (V : Config G' n) (Φ : Config G n → 𝕜),
      let B : Finset G' := Finset.univ
      let f := fun q : Config G n => Φ q * X.freeAffineFactor ⟨B, m, V, q⟩
      let pullback := ∫ η, ∫ ξ, f (X.chartConfig B m V η ξ)
        ∂X.chartMeasure B m V ∂productUnif (X.fixed B m) n
      let gaussian := X.freeVolume B m *
        ∫ η, ∫ Z, X.freeNoiseIntegrand ⟨B, m, V, X.sample B m V η Z⟩ Φ
          ∂X.noise n B m ∂productUnif (X.fixed B m) n
      Measurable Φ → (∃ C, ∀ q, ‖Φ q‖ ≤ C) → X.IsTested ⟨B, m, V, fun x => X.parent V x⟩ B →
      (∀ q, Φ q ≠ 0 → ∀ x ∈ X.free B m, X.turnSq V q x < 1) →
        P (∫ q, f q ∂productUnif G n) pullback gaussian

/-- Change probability area to graph coordinates (p.exp.product/identity, L1421–L1425,
L1494–L1499). Uses the product `Bg.SphereGraphChart` on the free sites with the fixed spins
held. The test and the selected half-square are measurable on this cap. -/
def FreeChartIntegral.Stmt : Prop :=
  FreeIntegralEstimate fun physical pullback _ => physical = pullback

/-- Change the tangent chart integral to window noise (p.exp.product/identity,
L1421–L1425, L1457–L1463, L1499). Uses `TangentIntegral`, `WindowLogDet`,
`RestrictedMatrixWalkDomain` and `RestrictedWindowDomain`. The series use the tested output
domain and the chart factor is `1/(T·q)`. -/
def FreeGaussianIntegral.Stmt : Prop :=
  FreeIntegralEstimate fun _ pullback gaussian => pullback = gaussian

/-- The free-spin integral (p.exp.product/identity, L1421–L1431, L1457–L1463, L1494–L1499). -/
def FreeIntegral.Stmt : Prop :=
  FreeIntegralEstimate fun physical _ gaussian => physical = gaussian

open Classical in
/-- **The finite expansion** (x.s45.factors, L1445-L1469, L1481-L1484): for given marks, declared
bonds and old labels, the sum over the choices of second terms of the products of factors is the
product of all `1 + φ`. At most one power of each exponent occurs, and the three powers add up to
`χ(e^W - 1)`. Finite algebra. -/
def OpenedProduct.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G]
    [Fintype G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (Γ : Finset (Finset G × Finset (EdgeOf G))), IsSignedCover (Γ.biUnion Prod.snd) Γ →
      (∀ α ∈ Γ, X.T.sites α.2 ⊆ α.1) → (∀ e ∈ Γ.biUnion Prod.snd, Sum.inl e ∈ s.m) →
        ∑ C ∈ (Finset.univ : Finset (Finset (StepLabel G G'))).filter fun C =>
            X.ValidSel C ∧ StepOn.patternOf C = s.m ∧ ∀ P J, .old P J ∈ C ↔ (P, J) ∈ Γ,
          ∏ l ∈ C, X.factor s l =
        (∏ α ∈ Γ, X.factor s (.old α.1 α.2)) * X.opened s

open Classical in
/-- **The factors of the second cutoffs are one where the product does not vanish** (L1489-L1491):
on the support of all tests and of the first cutoffs, the compulsory factor and the product of all
`1 + φ_λ` are the exponentials of all exponents, without cutoffs. The normalisation is
`(a_g e^{ν°})` per site, in front of the integral. With this statement the integrands of
`MarkExpansion` and of the selections agree. -/
def CutoffsOne.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ _ _ _ X => ∀ [Fintype G] [Fintype G']
      (s : StepState n G G') (act : Finset (EdgeOf G)) (A : G' → Option Lattice),
      s.B = Finset.univ → X.IsTested s Finset.univ → (∀ Y k, A Y = some k → k ∈ X.g.block) →
        ((X.marked s act A : ℝ) : 𝕜) * X.opened s =
          ((X.allTests s act (fun Y =>
            if X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) then A Y else none) *
            ((gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card *
              Real.exp (-X.b * X.assigned s A - ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
                ∑ x ∈ X.free s.B s.m, (X.nu s.B s.m x - X.nuFree n (X.T.lift x)))) *
            ∏ x ∈ X.free s.B s.m, X.cutA (X.turnSq s.V s.q x) : ℝ) : 𝕜) *
          ((∏ x ∈ X.free s.B s.m, (X.within s.m 14 (X.T.sitePlace x)
            ((inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹ - 1) + 1) : ℝ) : 𝕜) *
          NormedSpace.exp (X.total s Finset.univ)

open Classical in
/-- In the gas of L1481–L1486, each tested summand reads the physical chart integral.
This is the guard step in the product identity. -/
theorem StepOn.gas_eq_testedIntegrals {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (X : StepOn 𝕜 n G G') (hu : 0 < X.u') (V : Config G' n) :
    X.selections.gas X.T' X.u' V =
      ∑ C ∈ (Finset.univ : Finset (Finset (StepLabel G G'))).filter (fun C =>
        X.selections.valid C ∧ X.selections.test X.T' X.u' V C ∧
          X.selections.outsOf C = Finset.univ.filter fun f => X.u' < ‖X.T'.diff V f‖),
        ∑ σ : X.drawn (X.selections.support C) (StepOn.patternOf C) → Option X.g.block,
          ∫ η, ∫ Z,
            let B := X.selections.support C
            let m := StepOn.patternOf C
            X.integrand B C V (X.choice B m σ) (X.sample B m V η Z)
            ∂X.noise n (X.selections.support C) (StepOn.patternOf C)
            ∂productUnif (X.fixed (X.selections.support C) (StepOn.patternOf C)) n := by
  unfold Selections.gas
  apply Finset.sum_congr rfl
  intro C hC
  exact X.weightIn_of_test hu (Finset.mem_filter.mp hC).2.2.1

end SigmaModel


