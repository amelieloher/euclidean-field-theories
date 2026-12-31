module

public import SigmaModel.Statements.Loc.RegionTree
public import SigmaModel.Statements.Loc.Density

/-! e.loc.ratio (L2886-L2896), u.s89.sparse (L2990-L2996) and
e.loc.difference (L2932-L2988, L3010-L3015). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- One-spin change costs for the pointwise actions (L2886-L2892). The (X) bound is for the
actual piecewise exponent, with all masks recomputed. `LocSmoothSiteSum.Stmt` gives
the anchor budget, `LocActionDerivative.Stmt` and shortest arcs bound the change of (U). -/
def LocSiteOscillation (C E : ℝ) {G : Type*} {n : ℕ}
    (b : ℝ) (U X : Config G n → ℝ) : Prop :=
  ∀ (x : G) (q q' : Config G n), Set.EqOn q q' ({x} : Set G)ᶜ →
    |U q - U q'| ≤ C * b ∧ |X q - X q'| ≤ C * b ^ E

open Classical in
/-- Positive complete partition ratios (L2893-L2895). In application the hypothesis is the
pointwise density identity `LocDensityIdentity.Stmt`, partition mass and scalar being
constant in (q). The one-site oscillation is summed over the region. -/
def LocCoverRatio.Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (n : ℕ)
    (K : WeightFamily ℝ n G) (u b C E : ℝ), 1 ≤ b → 1 ≤ E → 0 ≤ C →
    ∀ (U X : Config G n → ℝ), LocSiteOscillation C E b U X →
    (∃ c : ℝ, ∀ q, T.coverSum K u q = Real.exp (c - U q - X q)) →
    ∀ A : Finset (Finset G), (A : Set (Finset G)).PairwiseDisjoint id →
    ∀ (fill : Finset G → Config G n → Config G n) (q : Config G n), ∀ S ⊆ A,
    ∀ a ∈ S,
    let Z := locRegionCover T K u A fill q
    let R := Z S / Z (S.erase a)
    0 < R ∧ |Real.log R| ≤ 2 * C * b ^ E * a.card

/-- Probability of nonsparseness (L2990-L2996). The simultaneous mark bound is
`LocBondTail.Stmt` at threshold `ε * u / 2`. The complement is measurable by finite
enumeration and continuous chords. The box tour uses `Bg.TourCount`. -/
def LocSparseProbability.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ P Pcut c : ℝ, 1 ≤ P → 1000 ≤ Pcut → 0 < c →
    ∃ c' C b₀ : ℝ, 0 < c' ∧ 0 < C ∧ 1 < b₀ ∧
    ∀ (b u ε : ℝ), b₀ ≤ b → 0 < u → 0 < ε →
    ∀ (t w l : ℕ) [NeZero t] [NeZero w], 4 ∣ t → 4 ∣ w →
    b ^ (P + 4) ≤ (min t w : ℝ) → b ^ (P + 3) ≤ (l : ℝ) →
    let T := Periods.square t w
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    (∀ I : Finset (EdgeOf (Site t w)),
      μ {q | ∀ e ∈ I, ε * u / 2 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-c * I.card * Real.log b ^ (2 * Pcut)))) →
    ∀ x : Site t w, μ {q | ¬ locSparseAt T (locMarks T q ε u) b P l x} ≤
      ENNReal.ofReal (C * Real.exp (-c' * l / b ^ (P + 1)))

open Classical in
/-- Deterministic one-site and mixed finite differences of (log Ξ) on the sparse event.
The total cost of inverse ratios is `LocCoverRatio.Stmt`. `LocSwitching.Stmt` cancels
unchanged components; `LocCoverTree.Stmt` controls the common set of terms. The hypotheses
on all compared configurations retain the common mark bookkeeping of L2878 and L3010.
`locCoverDifferenceAssembly` uses `LocRegionDifference.Stmt` and `LocSparseFootprint.Stmt`. -/
def LocCoverDifference.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (C E C_M ε : ℝ), 0 ≤ C → 1 ≤ E → 0 < C_M → 0 < ε → ε ≤ 1 →
    ∀ P : ℝ, E + 10 < P →
    ∃ c C' b₀ : ℝ, 0 < c ∧ 0 < C' ∧ 1 < b₀ ∧
    ∀ (b u ω : ℝ) (t w M l : ℕ) [NeZero t] [NeZero w], b₀ ≤ b → 0 < u →
    (Real.sqrt b)⁻¹ ≤ u → 1 ≤ M → (M : ℝ) ≤ C_M * Real.log b ^ 2 →
    b ^ (P + 4) ≤ (min t w : ℝ) → b ^ (P + 3) ≤ (l : ℝ) →
    ω ≤ Real.exp (-(Real.log b) ^ 100) →
    let T := Periods.square t w
    ∀ (K : WeightFamily ℝ n (Site t w)), K.IsRegular T M u 64 ω →
    ∀ (U X : Config (Site t w) n → ℝ), LocSiteOscillation C E b U X →
    (∃ c₀, ∀ q, T.coverSum K u q = Real.exp (c₀ - U q - X q)) →
    ∀ base : Config (Site t w) n, let I := locMarks T base ε u
    let A := locRegions T I ⌈b ^ 2⌉₊
    ∀ (fill : Finset (Site t w) → Config (Site t w) n → Config (Site t w) n),
    (∀ a ∈ A, ∀ x ∈ a, DependsOn (fun q => fill a q x) (T.locBoundary a)) →
    (∀ q, LocRegionNear base q ε u → ∀ a ∈ A, T.IsShortFilling a u q (fill a q)) →
    ∀ x, locSparseAt T I b P l x →
    let f := fun q => Real.log (T.coverSum K u q)
    let err := C' * Real.exp (-c * l / (M : ℝ) ^ 2)
    ∀ (q : Config (Site t w) n) (v : Sph n), LocRegionNear base q ε u →
    LocRegionNear base (Function.update q x v) ε u →
    ((∀ e ∈ I, l ≤ min (T.graphDist x e.1) (T.graphDist x (T.tip e))) →
      |f (Function.update q x v) - f q| ≤ err) ∧
    ∀ (y : Site t w) (z : Sph n), x ≠ y → l ≤ T.graphDist x y →
    LocRegionNear base (Function.update q y z) ε u →
    LocRegionNear base (Function.update (Function.update q x v) y z) ε u →
    |f (Function.update (Function.update q x v) y z) -
      f (Function.update q x v) - f (Function.update q y z) + f q| ≤ err

/-- Pointwise one-site exponent change of L2886-L2892. The exponent is a number, fixed
before all data; the coefficient bounds enter only the constant and the threshold. Smooth terms are counted by `LocSmoothSiteSum.Stmt`, polynomial paths by
`CoefBound`, and the number of kinetic masks which can change is bounded using
`StepGeometry.IsValid`. The bare energy is handled by the four bonds through the site. -/
def LocExponentOscillation.Stmt : Prop :=
  ∃ E : ℕ, 1 ≤ E ∧ ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (K : StepRules) (φ : ℝ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    K.geom.IsValid φ L C_L → K.geom.c₀ ≤ 1 → (∀ k, CoefBound (K.poly k) σ C_L) →
    ∀ P Dlog : ℝ, 1000 ≤ P →
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (i : ℕ) (b : ℝ), s.L = L → s.P = P → s.D = Dlog →
    2 ≤ s.H → i ≤ s.N → s.InRange i b → b₀ ≤ b →
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (F : TermFamily ℝ n G),
      F.IsRegular T 8 (s.M i) (s.u i) 64 (s.δ i) →
    ∀ (x : G) (q q' : Config G n), Set.EqOn q q' ({x} : Set G)ᶜ →
      |locExponent T K i b (s.u i) F false 0 q q -
        locExponent T K i b (s.u i) F false 0 q' q'| ≤ C * b ^ E

end SigmaModel

