module

public import SigmaModel.Defs.Spin.Means
public import SigmaModel.Statements.Spin.Prediction

/-!
# Descendant averages

p.spin.means/i and /ii (L3605–L3617, proof L3619–L3642).
The observations and moments refer to the same Loc history, including when
k=j. The comparison allows both coordinate lines.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- Setup for a translated ordinary cell. Coordinates are relative to the grid
origin as in `TorusChain.LocHistory`. -/
def SpinMeanSetup {n : ℕ} (φ : ℝ → ℝ) (K : StepRules) (s : StepScales n) (A : ℝ)
    (F : FormClass) (σpoly : ℕ → ℕ → ℝ) (β M₀ : ℝ) (b B : ℕ → ℝ)
    (Y : ℕ → BulkPart ℝ n) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) : Prop :=
  K.grid = (fun _ => ordinaryGrid φ s.L) ∧
  SpinActionInput K s F κ σpoly A β b Y ∧ (∀ k, IsForm F (κ k)) ∧ IsFreeTower K.grid κ C ∧
  K.sym = Finset.univ ∧ (∃ _ : NeZero s.L, K.geom.IsValid φ s.L A) ∧ K.geom.c₀ ≤ 1 ∧
  (∀ i, CoefBound (K.poly i) σpoly A) ∧ 1000 ≤ s.P ∧ 2 ≤ s.H ∧
  LocChordScales s s.L s.P s.D s.H M₀ β b B

/-- Loc's regular rules from the Spin setup and the ordinary-grid bounds. -/
theorem SpinMeanSetup.rules {n : ℕ} {φ : ℝ → ℝ} {K : StepRules} {L : ℕ} [NeZero L]
    {P D H : ℝ} {N : ℕ} {A : ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {β M₀ : ℝ} {b B : ℕ → ℝ}
    {Y : ℕ → BulkPart ℝ n} {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    {Agrid : ℕ → ℝ} (hA : (ordinaryGrid φ L).IsRegular Agrid)
    (h : SpinMeanSetup φ K (⟨L, H, P, D, N⟩ : StepScales n) A F σpoly β M₀ b B Y κ C) :
    LocRegularRules K φ L Agrid A σpoly :=
  ⟨hA, h.1, h.2.2.2.2.1, h.2.2.2.2.2.1.2, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- The transverse and longitudinal moment estimates in L3611.
Inputs: the test telescope, the weighted estimates of `l.spin.errors/ii`,
and the elementary counting of descendants in L3620–L3623. -/
def SpinMeanAxes {n : ℕ} (K : StepRules) (L l k m : ℕ) (β : ℝ) (b B : ℕ → ℝ)
    (p : ℝ≥0) (A : ℝ) (X : TorusChain) : Prop :=
  let j := k + m
  let μ := X.locHistoryLaw (n := n) K.grid b β j
  let atK : Fin (j + 1) := ⟨k, by dsimp [j]; omega⟩
  let atJ : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
  let d := L ^ m
  let Z := spinAmplitude n l (B k) (B j)
  ∀ (Y : Lattice) (line : Option (Fin 2 × Fin d)),
    let V := fun q : X.LocHistory j n => spinMeanHarmonic l k d Z X Y line (q atK)
    let U := fun q : X.LocHistory j n => harmonic l (q atJ ((X.per j).proj Y))
    SpinLpLe μ p (V - U) (A * spinNoise (b j)) ∧
    SpinLpLe μ p (fun q => inner ℝ (V q) (U q) - 1) (A * spinNoise (b j) ^ 2)

/-- p.spin.means/i, L3608–L3612. Measurability follows from the restriction maps
and the continuous spherical harmonics. The last estimate uses L3630 and the
transverse estimate at a doubled moment. -/
def SpinMeanMomentStatement (axesOnly : Bool) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P D H M₀ : ℝ), 0 < A →
    ∀ (l : ℕ) (p : ℝ≥0), 1 ≤ l → 1 ≤ p →
    ∃ C' P₀ : ℝ, 0 < C' ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y₀ : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L, H, P, D, N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y₀ κ C →
    ∀ k m : ℕ, k + m ≤ N → b₀ ≤ B (k + m) →
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let j := k + m
      let X := rectChain (towerSide L t j) (towerSide L w j)
      X.IsAdmitted K.grid s A j →
      LocMargin L N j (towerSide L t j 0) (towerSide L w j 0) (B j) Pper →
      if axesOnly then
        SpinMeanAxes (n := n) K L l k m β b B p C' X ∧
        SpinMeanAxes (n := n) K L l k m β b B (2 * p) C' X
      else SpinMeanAxes (n := n) K L l k m β b B p C' X ∧
      ∀ (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ m))),
        let μ := X.locHistoryLaw (n := n) K.grid b β j
        let atK : Fin (j + 1) := ⟨k, by dsimp [j]; omega⟩
        let Z := spinAmplitude n l (B k) (B j)
        SpinLpLe μ p (fun q => ‖spinMeanHarmonic l k (L ^ m) Z X Y line (q atK)‖ - 1)
          (C' * spinNoise (b j) ^ 2)

/-- p.spin.means/i, L3619–L3629. The axis bounds at the two orders used in
the assembly of the length bound. -/
def SpinMeanAxisMoments.Stmt : Prop := SpinMeanMomentStatement true

/-- p.spin.means/i, L3608–L3612. The length clause uses L3630. -/
def SpinMeanCloseness.Stmt : Prop := SpinMeanMomentStatement false

/-- p.spin.means/ii, L3613–L3617, proof L3633–L3642.
The radial corrections are chosen independently of the weights, by L3639.
Inputs: the prediction telescope, the unprojected defect sum, `SpinLinear` and
Loc chords. Distinct cells means distinct coarse labels modulo the periods. -/
def SpinMeanLinearComparison.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P D H M₀ : ℝ), 0 < A →
    ∀ (p : ℝ≥0), 1 ≤ p →
    ∃ C' P₀ : ℝ, 0 < C' ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y₀ : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L, H, P, D, N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y₀ κ C →
    ∀ k m : ℕ, k + m ≤ N → b₀ ≤ B (k + m) →
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let j := k + m
      let X := rectChain (towerSide L t j) (towerSide L w j)
      X.IsAdmitted K.grid s A j →
      LocMargin L N j (towerSide L t j 0) (towerSide L w j 0) (B j) Pper →
      ∀ (S : Finset Lattice), Set.InjOn (X.per j).proj S →
      ∀ line : S → Option (Fin 2 × Fin (L ^ m)),
        let μ := X.locHistoryLaw (n := n) K.grid b β j
        let atK : Fin (j + 1) := ⟨k, by dsimp [j]; omega⟩
        let atJ : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
        let Z := spinAmplitude n 1 (B k) (B j)
        let g₀ := spinNoise (b j)
        ∃ R : S → X.LocHistory j n → ℝ,
          (∀ Y, SpinLpLe μ p (R Y) (C' * g₀ ^ 2)) ∧
          ∀ c : S → ℝ, (∀ Y, 0 ≤ c Y) → (∑ Y, c Y) = 1 →
          SpinLpLe μ p
            (fun q => ∑ Y, c Y •
              (spinMeanVector k (L ^ m) Z X Y.1 (line Y) (q atK) -
                spinMeanLinear K.grid C k m (L ^ m) X Y.1 (line Y) (q atJ) -
                R Y q • (q atJ ((X.per j).proj Y.1) : Amb n)))
            (C' * (g₀ * Real.sqrt (∑ Y, (c Y) ^ 2) + g₀ ^ 3))

/-- p.spin.means, L3608–L3617. The degree-one comparison and the harmonic
moments can be used independently. -/
def SpinMeans.Stmt : Prop := SpinMeanCloseness.Stmt ∧ SpinMeanLinearComparison.Stmt

end

end SigmaModel


