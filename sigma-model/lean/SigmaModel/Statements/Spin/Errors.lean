module

public import SigmaModel.Statements.Spin.Divergence
public import SigmaModel.Statements.Spin.Means

/-!
# One-step prediction defects

l.spin.errors/i and /ii (L3556–L3567, proof L3569–L3602).
The weak divergence is componentwise, in the actual Bayes law. Projection
onto a future harmonic freezes the axis in each input derivative.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- A tensor-valued tangent field represented by its real tensor components. -/
abbrev SpinTensorField (G : Type) (n l : ℕ) := G → (Fin l → Fin n) → Amb n

/-- Contract the tensor component of a field against an output tensor. -/
def spinFieldProject {G : Type} {n l : ℕ} (U : SpinTensorField G n l)
    (E : Tensor n l) (y : G) : Amb n :=
  ∑ j, E j • U y j

/-- The pointwise weak identities and the joint-norm bounds in L3557–L3561. -/
def SpinLocalErrors {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinPredictionData n l g b k) (β : ℝ) (X : TorusChain)
    (m : ℕ) (x : Lattice) (p : ℝ≥0) (M A : ℝ) : Prop :=
  open Classical in
  let i := k + m
  let T := X.per i
  let T' := X.per (i + 1)
  let o := ancestor g k x m
  let O := ancestor g k x (m + 1)
  let μ := X.spinJoint (n := n) g b β i
  let E := fun V : Config (X.Grp (i + 1)) n => harmonic l (V (T'.proj O))
  let g₀ := spinNoise (b i)
  let S := spinPredWindow g b k m x
  let F := fun (v : X.Grp i → Amb n) => D.test m x (fun y : S => v (T.proj y.1))
  ∃ (U : Config (X.Grp i) n × Config (X.Grp (i + 1)) n → SpinTensorField (X.Grp i) n l)
    (err : Config (X.Grp i) n × Config (X.Grp (i + 1)) n → Tensor n l),
    StronglyMeasurable U ∧
    SpinLpLe μ p err (A * (b i) ^ (-M)) ∧
    (∀ V j, SpinWeakDivergence (X.locBelow g b β i V)
      (fun q y => U (q, V) y j) (fun q => D.defect X m x q V j - err (q, V) j)) ∧
    ∀ y : X.Grp i,
      let w := spinDecay (T.dist y (T.proj o))
      (∀ q V j,
        (y ∉ (spinWindow o (6 * spinRadius 1 (b i))).image T.proj → U (q, V) y j = 0) ∧
        ‖U (q, V) y j‖ ≤ A * g₀ ^ 2 * w) ∧
      SpinLpLe μ p (fun q => spinFieldProject (U q) (E q.2) y) (A * g₀ ^ 3 * w) ∧
      SpinLpLe μ p (fun q =>
        (spinSiteDeriv (fun v => inner ℝ (F v) (E q.2)) q.1 y).toReal) (A * g₀ * w)

/-- l.spin.errors/i, L3557–L3561, proof L3569–L3591. Inputs: `SpinPrediction`,
`SpinDivergenceTransfer`, `Bg.GaussianInverseEnvelope`, local chord moments.
For the projected field use the affine envelope of the first term of the same
finite series, and an arbitrarily small remainder from the higher terms. -/
def SpinErrorFields.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P Dlog H M₀ A' : ℝ), 0 < A →
  ∀ (l : ℕ) (p : ℝ≥0) (M : ℝ) (d : ℕ), 1 ≤ l → 1 ≤ p → 1 + spinNu n l < M →
  ∃ C' P₀ : ℝ, 0 < C' ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
  ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y₀ : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L, H, P, Dlog, N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y₀ κ C →
    ∀ k j : ℕ, k ≤ j → j ≤ N → b₀ ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t j) (towerSide L w j)
      X.IsAdmitted K.grid s A j →
      LocMargin L N j (towerSide L t j 0) (towerSide L w j 0) (B j) Pper →
      ∀ D : SpinPredictionData n l K.grid b k, SpinPredictionTests C B j A' d D →
        SpinPredictionMoments C B j β p M A' X D →
        ∀ m < j - k, ∀ x : Lattice, SpinLocalErrors D β X m x p M C'

/-- l.spin.errors/ii, L3562–L3567, proof L3593–L3602. The scalar estimate
before the spatial Young inequality. The test is C¹ when p≥2. Integrability is
given by the displayed Lp and pointwise weak-divergence hypotheses. -/
def SpinErrorEnergy.Stmt : Prop :=
  open Classical in
  ∀ (p : ℝ≥0), 2 ≤ p →
    ∃ C : ℝ, 0 < C ∧
  ∀ {X G : Type} [MeasurableSpace X] [Fintype G] {n : ℕ}
    (μ : Measure (Config G n × X)) [IsProbabilityMeasure μ]
    (π : X → Measure (Config G n)),
    (∀ h : Config G n × X → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q, v) ∂π v) ∂μ.map Prod.snd) →
    ∀ (D : (G → Amb n) × X → ℝ) (U : Config G n × X → G → Amb n)
      (err : Config G n × X → ℝ) (E : ℝ) (a b : G → ℝ),
      StronglyMeasurable U → 0 ≤ E → (∀ y, 0 ≤ a y ∧ 0 ≤ b y) →
      (∀ v, SpinCOne (fun q => D (q, v))) →
      (∀ v, SpinWeakDivergence (π v) (fun q => U (q, v))
        (fun q => D (Bg.ambientConfig q, v) - err (q, v))) →
      MemLp (fun q => D (Bg.ambientConfig q.1, q.2)) (p : ℝ≥0∞) μ →
      SpinLpLe μ p err E →
      (∀ y, SpinLpLe μ p (fun q => U q y) (a y) ∧
        SpinLpLe μ p (fun q => (spinSiteDeriv (fun v => D (v, q.2)) q.1 y).toReal) (b y)) →
      eLpNorm (fun q => D (Bg.ambientConfig q.1, q.2)) (p : ℝ≥0∞) μ ≤
          ENNReal.ofReal (C * (Real.sqrt (∑ y, a y * b y) + E))

/-- The mass of the absolute coefficients over one ancestor on the actual period. -/
def spinAncestorMass {G : Type} [AddCommGroup G] (T : Periods G) (g : ℕ → StepGrid)
    (k m : ℕ) (c : Lattice →₀ ℝ) (y : G) : ℝ :=
  open Classical in
  c.sum fun x a => if T.proj (ancestor g k x m) = y then |a| else 0

/-- l.spin.errors/ii, L3562–L3567, proof L3593–L3602.
Inputs: `SpinLocalErrors`, the derivative bounds on the tests,
`SpinErrorEnergy`, spatial Young and the parent-path chord moments.
The sums are with counting measure on the level-i torus. -/
def SpinGroupedErrors.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ F : FormClass, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (σpoly : ℕ → ℕ → ℝ) (A P Dlog H M₀ A' : ℝ), 0 < A →
  ∀ (l : ℕ) (p : ℝ≥0) (M : ℝ) (d : ℕ), 1 ≤ l → 2 ≤ p → 1 + spinNu n l < M →
  ∃ C' P₀ : ℝ, 0 < C' ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ b₀ : ℝ, 1 < b₀ ∧
  ∀ (N : ℕ) (β : ℝ) (b B : ℕ → ℝ) (Y₀ : ℕ → BulkPart ℝ n)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L, H, P, Dlog, N⟩
    SpinMeanSetup φ K s A F σpoly β M₀ b B Y₀ κ C →
    ∀ k j : ℕ, k ≤ j → j ≤ N → b₀ ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let X := rectChain (towerSide L t j) (towerSide L w j)
      X.IsAdmitted K.grid s A j →
      LocMargin L N j (towerSide L t j 0) (towerSide L w j 0) (B j) Pper →
      ∀ D : SpinPredictionData n l K.grid b k, SpinPredictionTests C B j A' d D →
      ∀ (m : ℕ) (hm : m < j - k),
        (∀ x, SpinLocalErrors D β X m x p M A') →
        let i := k + m
        let T := X.per i
        let atI : Fin (j + 1) := ⟨i, by dsimp [i]; omega⟩
        let atNext : Fin (j + 1) := ⟨i + 1, by dsimp [i]; omega⟩
        let atJ : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
        let μ := X.locHistoryLaw (n := n) K.grid b β j
        ∀ c : Lattice →₀ ℝ,
          let Δ := fun q : X.LocHistory j n =>
            c.sum fun x a => a • D.defect X m x (q atI) (q atNext)
          let Γ := spinAncestorMass T K.grid k m c
          let a := spinNoise (b i) * Real.sqrt (∑ y, Γ y ^ 2)
          let e := (b i) ^ (-M) * c.sum (fun _ t => |t|)
          SpinLpLe μ p Δ (C' * (a + e)) ∧
          ∀ Y : X.Grp j,
            (∀ x ∈ c.support, (X.per j).proj (ancestor K.grid k x (j - k)) = Y) →
            SpinLpLe μ p (fun q => inner ℝ (Δ q) (harmonic l (q atJ Y)))
              (C' * (((j - i : ℕ) : ℝ) * spinNoise (b j) * a + e))

end

end SigmaModel
