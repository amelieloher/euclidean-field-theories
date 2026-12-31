module

public import SigmaModel.Defs.Exp.Opened
public import SigmaModel.Statements.Exp.Main

/-!
# Torus and plane, symmetries, complex families (paper, L1049, L1090-L1093, L1749-L1753, L2112)

The formulas for the output are the same on the plane and on every torus. `TorusWeights` and
`OutputAgrees` say that small supports carry the values of the plane: this is `BulkPart.Agrees` for
the output, with the same number `w` in units of blocks. `WeightSymmetry` and `OutputSymmetry` give
translations and square symmetries of the output of the plane. All choices in the definitions are
invariant (midpoints of bonds, centres of blocks, equal weights at the ends of a bond, both
coordinate paths), so no average over the symmetries is taken: on a torus whose periods are not
invariant an average before folding would not commute with the integrals. `HolomorphicOutput` is the
analyticity in the input families which Section 16 needs.
-/

@[expose] public section

open Filter
open scoped Matrix

namespace SigmaModel

open Bg.Polymer

/-- `X` is the step on tori which belongs to the step `X₀` on the plane: the same data, and input
families which agree on supports in balls of radius `ℓ w/4`; the periods of the blocks are at least
`w`. -/
structure StepOn.IsFolded {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] (X : StepOn 𝕜 n G G') (X₀ : StepOn 𝕜 n Lattice Lattice) (w : ℝ) : Prop where
  /-- the same data -/
  data : X₀.toStepData = X.toStepData
  /-- the plane -/
  plane : X₀.T = Periods.plane ∧ X₀.T' = Periods.plane
  /-- long periods -/
  long : X.T'.Long w
  /-- the input families agree -/
  agrees : (⟨0, X₀.F, X₀.K⟩ : BulkPart 𝕜 n).Agrees X.T (X.g.side * w) X.F X.K

open Classical in
/-- Geometry of small selections (p.exp.log, L1049–L1055, L1471–L1477, L1752, L2112).
Projection retains supports and anchors and is injective on the labels. Conversely a selection
with a small lifted support lifts through the full parent-block layer.
Uses `SmallLayerProjection`. -/
def TorusSelectionGeometry.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ K r δ κ X =>
    ∀ (X₀ : StepOn 𝕜 n Lattice Lattice) (w : ℝ),
      X₀.IsRegular r K δ κ true → X.IsFolded X₀ w →
        let f := projLabel X.T X.T'
        (∀ C : Finset (StepLabel Lattice Lattice), IsSmallSet w (supportUnion X₀.supp C) →
          X₀.ValidSel C → X.ValidSel (C.image f) ∧ Set.InjOn f C ∧
            (∀ l ∈ C, X.supp (f l) = (X₀.supp l).image X.T'.proj ∧
              ∀ o ∈ supportUnion X₀.supp C, X.anchor (f l) (X.T'.proj o) = X₀.anchor l o)) ∧
        ∀ (P : Finset Lattice) (C : Finset (StepLabel G G')), IsSmallSet w P →
          X.ValidSel C → supportUnion X.supp C = P.image X.T'.proj →
            ∃ C₀, X₀.ValidSel C₀ ∧ C₀.image f = C ∧ supportUnion X₀.supp C₀ = P

open Classical in
/-- Integral of a projected small selection (p.exp.product/local, L1505; p.exp.log, L1752,
L2112). The guard and the physical chart integrals transport on the common lift.
Uses `TorusSelectionGeometry`, `WeightLocal` and `WindowLocal`. -/
def TorusSelectionIntegral.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {_ G'} _ _ _ K r δ κ X =>
    ∀ (X₀ : StepOn 𝕜 n Lattice Lattice) (w : ℝ),
      X₀.IsRegular r K δ κ true → X.IsFolded X₀ w →
        let f := projLabel X.T X.T'
        ∀ C : Finset (StepLabel Lattice Lattice), IsSmallSet w (supportUnion X₀.supp C) →
          X₀.ValidSel C →
            ∀ V : Config G' n, X.selections.weight (C.image f) V =
              X₀.selections.weight C fun Y => V (X.T'.proj Y)

/-- Small selections and their weights on the torus (p.exp.log, L1049–L1055, L1752, L2112). -/
def TorusWeights.Stmt : Prop :=
  TorusSelectionGeometry.Stmt ∧ TorusSelectionIntegral.Stmt

theorem torusWeights (hg : TorusSelectionGeometry.Stmt) (hw : TorusSelectionIntegral.Stmt) :
    TorusWeights.Stmt :=
  ⟨hg, hw⟩

/-- **The output on tori agrees with the bulk** (L1049, L1055, L1089, L2137): the families
`smoothOut, lowOut, coverOut` of a torus have the values of the plane on supports in balls of radius
`w/4`. Uses `TorusWeights`, `LogTupleBounds` and
`LogJoinBounds`; the scalar subtractions are common. -/
def OutputAgrees.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {_ _} _ _ _ K r δ κ X =>
    ∀ (X₀ : StepOn 𝕜 n Lattice Lattice) (w : ℝ),
      X₀.IsRegular r K δ κ true → X.IsFolded X₀ w →
        (⟨0, X₀.smoothOut, X₀.coverOut⟩ : BulkPart 𝕜 n).Agrees X.T' w X.smoothOut X.coverOut ∧
        (⟨0, X₀.lowOut, X₀.coverOut⟩ : BulkPart 𝕜 n).Agrees X.T' w X.lowOut X.coverOut

open Classical in
/-- The families `F, K` of the plane are invariant under translations and under the symmetries `sym`
(the fields `translate`, `square` of `BulkPart.IsRegular`). -/
structure IsSymmetricPair {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (sym : Finset (Bool × Bool × Bool))
    (F : TermFamily 𝕜 n Lattice) (K : WeightFamily 𝕜 n Lattice) : Prop where
  /-- translations -/
  translate : ∀ (a o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) q,
    F (o + a) (P.image (· + a)) (E.image fun e => (e.1 + a, e.2)) q = F o P E (fun x => q (x + a)) ∧
      K (P.image (· + a)) (E.image fun e => (e.1 + a, e.2)) q = K P E fun x => q (x + a)
  /-- square symmetries -/
  square : ∀ h ∈ sym, ∀ (o : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) q,
    F (symMap h o) (P.image (symMap h)) (E.image (symEdge h)) q =
      F o P E (fun x => q (symMap h x)) ∧
      K (P.image (symMap h)) (E.image (symEdge h)) q = K P E fun x => q (symMap h x)

open Classical in
/-- Whole-block translations of the plane weights (p.exp.log, L1092–L1093, L1752).
Projection of the integral reads the translated support, including the local guard. -/
def WeightTranslation.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n Lattice Lattice) (r : ℕ)
      (δ κ : ℝ), X.toStepData = X₀ → X.IsRegular r K δ κ true → X.T = Periods.plane →
        X.T' = Periods.plane →
      IsSymmetricPair X.sym X.F X.K → ∀ C : Finset (StepLabel Lattice Lattice),
        ∀ a : Lattice, (X.ValidSel (C.image (shiftLabel X.g a)) ↔ X.ValidSel C) ∧
          (X.ValidSel C → (∀ l ∈ C, ∀ o,
              X.supp (shiftLabel X.g a l) = (X.supp l).image (· + a) ∧
              X.anchor (shiftLabel X.g a l) (o + a) = X.anchor l o) ∧
            ∀ V, X.selections.weight (C.image (shiftLabel X.g a)) V =
              X.selections.weight C fun Y => V (Y + a))

open Classical in
/-- Square symmetries of the plane weights (p.exp.log, L1092–L1093, L1749–L1753).
The inclined grids use quarter turns. The affine action is about the block centre. -/
def WeightSquareSymmetry.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n Lattice Lattice) (r : ℕ)
      (δ κ : ℝ), X.toStepData = X₀ → X.IsRegular r K δ κ true → X.T = Periods.plane →
        X.T' = Periods.plane →
      IsSymmetricPair X.sym X.F X.K → ∀ C : Finset (StepLabel Lattice Lattice),
        ∀ h ∈ X.sym, (X.ValidSel (C.image (symLabel X.g h)) ↔ X.ValidSel C) ∧
          (X.ValidSel C → (∀ l ∈ C, ∀ o,
              X.supp (symLabel X.g h l) = (X.supp l).image (symMap h) ∧
              X.anchor (symLabel X.g h l) (symMap h o) = X.anchor l o) ∧
            ∀ V, X.selections.weight (C.image (symLabel X.g h)) V =
              X.selections.weight C fun Y => V (symMap h Y))

/-- Plane symmetries of the weights (p.exp.log, L1752). -/
def WeightSymmetry.Stmt : Prop :=
  WeightTranslation.Stmt ∧ WeightSquareSymmetry.Stmt

theorem weightSymmetry (hT : WeightTranslation.Stmt) (hS : WeightSquareSymmetry.Stmt) :
    WeightSymmetry.Stmt :=
  ⟨hT, hS⟩

/-- **Symmetries of the output** (L1092-L1093, L1749-L1753): on the plane the output families have
the translations and the square symmetries of the class. Uses `WeightSymmetry`; the sums converge
absolutely by `LogTupleBounds` and `LogJoinBounds`, and the maps of labels are bijections. -/
def OutputSymmetry.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n Lattice Lattice) (r : ℕ)
      (δ κ : ℝ), X.toStepData = X₀ → X.IsRegular r K δ κ true → X.T = Periods.plane →
        X.T' = Periods.plane →
      IsSymmetricPair X.sym X.F X.K →
        IsSymmetricPair X.sym X.smoothOut X.coverOut ∧ IsSymmetricPair X.sym X.lowOut X.coverOut

/-- **The output is holomorphic in the input families** (used in l.count.contract, L6974-L6977,
L7030-L7037): along a family of complex inputs which is holomorphic for each term and regular with
the same amplitudes, every term of the output is holomorphic. The Gaussian law, charts, marks and
supports do not depend on the input. The undifferentiated sums use
`LogTupleBounds` and `LogJoinBounds`. -/
def HolomorphicOutput.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ => ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
      (T' : Periods G') (F : ℂ → TermFamily ℂ n G) (k : ℂ → WeightFamily ℂ n G) (U : Set ℂ) (r : ℕ)
      (δ κ : ℝ), let X : ℂ → StepOn ℂ n G G' := fun z => ⟨X₀, T, T', F z, k z⟩
      IsOpen U → (∀ z ∈ U, (X z).IsRegular r K δ κ true) →
      (∀ o P E q, DifferentiableOn ℂ (fun z => F z o P E q) U) →
      (∀ P J q, DifferentiableOn ℂ (fun z => k z P J q) U) →
        ∀ o P E V, DifferentiableOn ℂ (fun z => (X z).smoothOut o P E V) U ∧
          DifferentiableOn ℂ (fun z => (X z).lowOut o P E V) U ∧
          DifferentiableOn ℂ (fun z => (X z).coverOut P E V) U

/-- Holomorphic rotation jets of any fixed selected part (p.exp.log, L6982, L7030–L7037).
The selection predicate is fixed on the input disk. The absolute jet majorants of
`LogTupleBounds`, restricted to the finite graph of the key, justify the locally uniform
series and differentiation in the output spins. Use `HolomorphicOutput` for signed values,
and the log norm estimate on the same disk for Cauchy's formula. -/
def HolomorphicJetOutput.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ => ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G)
      (T' : Periods G') (F : ℂ → TermFamily ℂ n G) (k : ℂ → WeightFamily ℂ n G) (U : Set ℂ) (r : ℕ)
      (δ κ : ℝ), let X : ℂ → StepOn ℂ n G G' := fun z => ⟨X₀, T, T', F z, k z⟩
      IsOpen U → (∀ z ∈ U, (X z).IsRegular r K δ κ true) →
      (∀ o P E q, DifferentiableOn ℂ (fun z => F z o P E q) U) →
      (∀ P J q, DifferentiableOn ℂ (fun z => k z P J q) U) →

        ∀ (sel : Tuple (Finset (StepLabel G G')) → Prop) o P E V,
          (∀ f ∈ E, ‖T'.diff V f‖ < 4 * X₀.u') →
          ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
            let jet := fun (f : Config G' n → ℂ) => iteratedFDeriv ℝ j
              (fun v : Fin j → ℝ => f (rotateSpins A v V)) 0 (fun i => Pi.single i 1)
            let output := fun z => jet ((X z).selections.smoothPart T' X₀.u' sel o P E)
            DifferentiableOn ℂ output U ∧
            TendstoLocallyUniformlyOn
              (fun (Y : Finset (Tuple (Finset (StepLabel G G')))) z =>
                -∑ c ∈ Y, jet ((X z).selections.smoothSummand T' sel o P E c))
              output atTop U

end SigmaModel

