module

public import SigmaModel.Defs.Gap.Annulus

/-!
# u.gap.annulus-coupling, l.gap.annulus, u.gap.ring-entropy/base,
# u.gap.rare-halving, u.gap.ratio-polynomial, u.gap.ratio-upgrade,
# u.gap.ring-entropy/step, l.gap.ratio
P2:L5900–6055.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- Conditional influence through all four openings, with the walls held fixed.
P2:L5912–5949. The coupling trials include all past reveals (ProbAdaptiveReveal).
The width constant is chosen before the radius and all assignments. -/
def GapOpeningCoupling.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected →
    ∀ A α M : ℝ, 1 ≤ A → 1 ≤ α → 1 ≤ M →
      ∃ A₁ C : ℝ, 0 < A₁ ∧ 0 < C ∧ ∃ r₀ : ℕ, 4 ≤ r₀ ∧
        ∀ j r, r₀ ≤ r → ∀ D : Rectangle (F j).w, D.valid →
          D.longest+4*r ≤ (F j).w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
          let u := r/4
          let z := 3*r/4
          let g := ⌈A₁*Real.log r⌉₊
          let W := openingWalls D u z g
          let P := openingCore D u g
          let Q := Finset.univ \ (D.expand z).sites
          g ≤ z-u ∧
          jointTV (F j).law D.sites W ≤ ENNReal.ofReal (C*(r:ℝ)^(-M)) ∧
          ∀ q q' : (F j).Array, (∀ x ∈ W, q x = q' x) →
            Bg.tv (marginal ((F j).given (W ∪ P) q) Q)
              (marginal ((F j).given (W ∪ P) q') Q) ≤ ENNReal.ofReal (C*(r:ℝ)^(-M))

/-- P2:L5902–5907, unconditional variation through an annulus. -/
def GapAnnulus.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → F.annularTV

/-- Seed entropy at exponent one; P2:L5966–5974. -/
def GapRingEntropyBase.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → F.centralEntropy 1

/-- Both bad-side tests have small unconditional probability; P2:L5982–5986.
The event is measurable, including its test at every possible piece value. -/
def GapBadSide.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ Y U : v.Sites, Disjoint Y U →
      MeasurableSet {q | v.badSide Y U q} ∧
      v.law {q | v.badSide Y U q} ≤ 66*jointTV v.law Y U

/-- Good ring mass is dominated by the unconditional ring law, with an exponent
constant independent of the fraction δ* used to select k. P2:L5989–5999.
The factorization premise is GapCutDensity and the eight-box geometry. -/
def GapGoodRing.Stmt : Prop :=
  ∀ C c D : ℝ, 0 < C → 0 < c → 0 < D → ∃ C₀ > (0 : ℝ),
    ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X), v.increments C c →
    ∀ k : ℕ, 1 ≤ k →
    ∀ (Y U₀ : Fin 8 → v.Sites) (V U : v.Sites),
      let Yall := V ∪ Finset.univ.biUnion Y
      Disjoint Yall U → (∀ i, U₀ i ⊆ U) →
      (∀ z : v.Array,
        |Real.log (v.conditionalDensity Yall U z /
          (v.density V z*∏ i, v.conditionalDensity (Y i) (U₀ i) z))| ≤ D*k) →
      ∀ P : v.Sites, P ⊆ U → ∀ q : v.Array,
        let Good := {z : v.Array | ∀ i, ¬v.badSide (Y i) (U₀ i) z}
        MeasurableSet Good ∧
        marginal ((v.given P q).restrict Good) Yall ≤
          ENNReal.ofReal (Real.exp (C₀*k)) • marginal v.law Yall

/-- Eventwise rare-mass contraction. P2:L5980–6026.
The uniform small ratio replaces the asymptotic s=o(r) in the recursion.
The proof removes the same integer number of layers at both ends. -/
def GapRareHalving.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular →
    ∀ A α : ℝ, 1 ≤ A → 1 ≤ α →
    ∃ B A₀ ε : ℝ, 0 < B ∧ 0 < A₀ ∧ 0 < ε ∧ ∃ r₀ : ℕ, 4 ≤ r₀ ∧
      ∀ j r, r₀ ≤ r → ∀ D : Rectangle (F j).w, D.valid →
        D.longest+4*r ≤ (F j).w → (D.longest : ℝ) ≤ A*(r:ℝ)^α →
        ∀ S T : (F j).Sites, S ⊆ D.sites → Disjoint T (D.expand r).sites →
        ∀ q : (F j).Array, ∀ l b : ℕ, r/4 ≤ l → l+b ≤ 3*r/4 → r/4 ≤ b →
          ∀ s : ℝ, A₀*Real.log r ≤ s → s ≤ ε*r →
          let π := (F j).given (S ∪ T) q
          let ρ := (F j).law
          ∃ k : ℕ, 2*k < b ∧ (k : ℝ) ≤ B*(s+1) ∧
            ∀ p : ℝ≥0∞, rareBound π ρ (D.ring l b) s p →
              rareBound π ρ (D.ring (l+k) (b-2*k)) (s/2)
                (p + ENNReal.ofReal ((r:ℝ)^(-2:ℝ)))

/-- Central entropy gives the polynomial pointwise upper estimate. P2:L6028–6038. -/
def GapRatioPolynomial.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → ∀ α : ℝ, 1 ≤ α → F.centralEntropy α → F.polynomialRatio α

/-- Insert the separated test rings, then use unconditional TV to gain all powers.
P2:L6040–6046. -/
def GapRatioUpgrade.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.annularTV → ∀ α : ℝ, 1 ≤ α →
      F.polynomialRatio α → F.ratioAt α

/-- Advance the entropy exponent by one half. P2:L6048–6054. -/
def GapRingEntropyStep.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → ∀ α : ℝ, 1 ≤ α → F.ratioAt α → F.centralEntropy (α+1/2)

/-- P2:L5955–5961, all-point density ratio. -/
def GapRatio.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → ∀ α : ℝ, 1 ≤ α → F.ratioAt α

end SigmaModel
