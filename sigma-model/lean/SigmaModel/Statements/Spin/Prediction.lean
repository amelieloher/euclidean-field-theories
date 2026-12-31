module

public import SigmaModel.Defs.Spin.Prediction
public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Statements.Loc.History
public import SigmaModel.Statements.Loc.Chords
public import SigmaModel.Statements.Spin.Action
public import SigmaModel.Statements.Spin.Harmonic
public import SigmaModel.Statements.Spin.Scales

/-!
# Normalized harmonic prediction

p.spin.prediction and u.s89.recursion (L3504–L3548). The corrected statement requires the
tests with their alignment factors because later sections apply the
same tests on other periods. The steps below use the literal Loc law.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- The companion G_i, expressed on the same lifted window as F_i. -/
def spinPredLinear {n : ℕ} (l : ℕ) (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (b : ℕ → ℝ) (k m : ℕ) (x : Lattice) (o : spinPredWindow g b k m x) :
    (spinPredWindow g b k m x → Amb n) → Tensor n l :=
  spinLinear l (spinSharp o (spinRadius 1 (b (k + m))) (predChain g C k m x))

/-- The pointwise estimates and the normalized scalar factors in L3506–L3514.
There is one continuation around the whole spin product, so the test and all
site derivatives have measurable restrictions to it. The two seminorm bounds are those of the
induction at L3524–L3533. They hold for the remainder `R` before its cutoff; after the cutoff the
derivative of the cutoff costs a power of the logarithm, as in the last bound (L3535). -/
def SpinPredictionTests {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (C : ℕ → Lattice → Lattice → ℝ) (B : ℕ → ℝ) (j : ℕ) (A : ℝ) (K : ℕ)
    (D : SpinPredictionData n l g b k) : Prop :=
  ∀ m ≤ j - k, ∀ x : Lattice,
    let i := k + m
    let S := spinPredWindow g b k m x
    let o := ancestor g k x m
    let F := D.test m x
    (∀ e : Sph n, F (fun _ => e) = harmonic l e) ∧ SpinEquivariant F ∧
    (m = 0 → ∀ q : Config S n, ∀ y : S, y.1 = x →
      F (Bg.ambientConfig q) = harmonic l (q y)) ∧
    (∃ U : Set (S → Amb n), IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
      ∀ q : Config S n, Bg.ambientConfig q ∈ U) ∧
    (m < j - k → 0 < D.factor m x ∧
      |D.factor m x - (1 - spinEigenvalue n l * (spinNoise (b i)) ^ 2 *
        predVar g C k m x / 2)| ≤ A * (spinNoise (b i)) ^ 4) ∧
    |D.amplitude m x / spinAmplitude n l (B k) (B i) - 1| ≤ A / B i ∧
    (∀ o' : S, o'.1 = o → ∃ R : (S → Amb n) → Tensor n l,
      SpinTestNear (b i) R ∧ SpinEquivariant R ∧
      (∀ q : Config S n, spinGood (b i) 3 q →
        F (Bg.ambientConfig q) = spinPredLinear l g C b k m x o' (Bg.ambientConfig q) +
          spinChordCutoff (Bg.descendingCutoff 1 2) (b i) (Bg.ambientConfig q) •
            R (Bg.ambientConfig q)) ∧
      spinSemi o' (b i) 1 6 R ≤ ENNReal.ofReal (A * spinNoise (b i) ^ 3) ∧
      spinSemi o' (b i) 1 10 (spinParallel o' R) ≤
        ENNReal.ofReal (A * spinNoise (b i) ^ 4)) ∧
    ∀ q : Config S n,
      ‖F (Bg.ambientConfig q)‖ ≤ A ∧
      ∀ y : S, spinSiteDeriv F q y ≤
        ENNReal.ofReal (A * spinDecay (euclNorm (y.1 - o))) ∧
        ∀ o' : S, o'.1 = o →
          spinSiteDeriv (F - spinPredLinear l g C b k m x o') q y ≤
            ENNReal.ofReal (A * spinNoise (b i) ^ 2 * (1 + Real.log (B i)) ^ K)

/-- The moment and conditional estimates on any eligible period. The output of
`spinBelowIter` is the pointwise Bayes version, by `LocHistoryKernels`.
Inputs for moment estimates: `SpinValue`, chord moments, and the deterministic recursion. -/
def SpinPredictionMoments {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (C : ℕ → Lattice → Lattice → ℝ) (B : ℕ → ℝ) (j : ℕ) (β : ℝ) (p : ℝ≥0)
    (M A : ℝ) (X : TorusChain) (D : SpinPredictionData n l g b k) : Prop :=
  ∀ m ≤ j - k, ∀ x : Lattice,
    let i := k + m
    let o := ancestor g k x m
    let T := X.per i
    let F := D.eval T m x
    let E := fun q : Config (X.Grp i) n => harmonic l (q (T.proj o))
    let μ := X.locMarginal (n := n) g b β i
    let g₀ := spinNoise (b i)
    SpinLpLe μ p (F - E) (A * g₀) ∧
    SpinLpLe μ p (fun q => inner ℝ (F q) (E q) - 1) (A * g₀ ^ 2) ∧
    (∀ o' : spinPredWindow g b k m x, o'.1 = o →
      let G := fun q => spinPredLinear (n := n) l g C b k m x o'
        (Bg.ambientConfig (spinRestrict T (spinPredWindow g b k m x) q))
      SpinLpLe μ p (F - G) (A * g₀ ^ 3) ∧
      SpinLpLe μ p (fun q => inner ℝ (F q - G q) (E q)) (A * g₀ ^ 4)) ∧
    (m < j - k →
      SpinLpLe (X.locMarginal g b β (i + 1)) p
        (fun V => ∫ q, D.defect X m x q V ∂X.locBelow g b β i V) (A * (b i) ^ (-M))) ∧
    SpinLpLe μ p
      (fun V => (D.amplitude m x)⁻¹ • X.spinBelowIter g b β k
        (fun q => harmonic l (q ((X.per k).proj x))) m V - F V)
      (A * (B i) ^ (1 - M))

/-- u.s89.recursion, L3522–L3526, used at L5173–L5184 and L7611–L7615.
One step of the aligned recursion with the cutoff of the remainder. -/
def SpinNextTest {n l k L : ℕ} [NeZero L] {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (C : ℕ → Lattice → Lattice → ℝ) (D : SpinPredictionData n l g b k)
    (aux : ∀ m : ℕ, SpinAuxiliary L (spinRadius 1 (b (k + m))) n) (m : ℕ) : Prop :=
  open Classical in
  let i := k + m
  let G := g i
  ∀ x : Lattice,
    let o := ancestor g k x m
    let Q := fun Y : spinPredWindow g b k (m + 1) x => (aux m).predictOn G o Y (D.test m x)
    ∀ Y : spinPredWindow g b k (m + 1) x, Y.1 = ancestor g k x (m + 1) →
    (∀ e : Sph n, Q Y (fun _ => e) = D.factor m x • harmonic l e) ∧
    ∀ V : Config (spinPredWindow g b k (m + 1) x) n,
    let G' := spinPredLinear l g C b k (m + 1) x Y
    let V₀ := Bg.ambientConfig V
    D.test (m + 1) x V₀ = G' V₀ +
      (if spinGood (b (i + 1)) 3 V then
        spinChordCutoff (Bg.descendingCutoff 1 2) (b (i + 1)) V₀ •
          ((D.factor m x)⁻¹ • Q Y V - G' V₀) else 0)

/-- p.spin.prediction, L3504–L3519, proof L3521–L3548.
Inputs: `SpinActionSmoothing`, `SpinCentredContraction`, `SpinContractionSource`,
`SpinDivergenceTransfer`, `TraceVariance`, the stiffness product estimate, and `SpinErrorSum`.
The tests and laws serve all endpoints and moments. Loc supplies measurable Bayes kernels
and their probability normalization. The one extra score power absorbs its moment constant
when applying the divergence transfer to this same action. -/
def SpinPrediction.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Agrid : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ), 0 < c₀ → 0 < c → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
    LocRegularRules K φ L Agrid A σpoly →
    ∀ (P Dlog H M₀ : ℝ), 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ (l : ℕ) (M : ℝ), 1 ≤ l → 1 + spinNu n l < M →
    ∃ (A' A₀ P₀ : ℝ) (K' d : ℕ) (Cscore Cmom : ℝ≥0 → ℝ),
    0 < A' ∧ 0 < A₀ ∧ 0 < P₀ ∧ (∀ p ≥ 1, 0 < Cscore p ∧ 0 < Cmom p) ∧
    ∀ Pper ≥ P₀, ∃ (b₀ : ℝ) (Bmom : ℝ≥0 → ℝ), 1 < b₀ ∧ (∀ p ≥ 1, b₀ ≤ Bmom p) ∧
    ∀ (β : ℝ) (N : ℕ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
      let s : StepScales n := ⟨L, H, P, Dlog, N⟩
      SpinActionInput K s F κ σpoly A β b Y → (∀ k, IsForm F (κ k)) → IsFreeTower K.grid κ C →
      (∀ i, (O i).IsRegularStep (K.grid i) Agrid F c₀ c Cst (κ i) (C i) (ε i) (ε (i + 1))) →
      LocChordScales s L P Dlog H M₀ β b B →
      ∃ R : ∀ i, (spinActionPatch (1 + Real.log (B i)) 0 → Amb n) → ℝ,
        (∀ i ≤ N, b₀ ≤ B i → ContDiff ℝ ∞ (R i) ∧
          (∀ q : Config (spinActionPatch (1 + Real.log (B i)) 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
            R i (Bg.ambientConfig (rotConfig g q)) = R i (Bg.ambientConfig q)) ∧
          (∀ (v : LocWord (spinActionPatch (1 + Real.log (B i)) 0) n)
            (q : Config (spinActionPatch (1 + Real.log (B i)) 0) n), v.IsUnit → v.length ≤ 6 →
            spinNoise (b i) ^ v.length * |Bg.rotWord v (R i) (Bg.ambientConfig q)| ≤
              A₀ * spinNoise (b i) ^ 6 * (1 + Real.log (B i)) ^ d) ∧
          ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
            let X := rectChain t w
            X.IsAdmitted K.grid s A i →
            LocMargin L N i (t 0) (w 0) (B i) Pper →
            ∀ p ≥ 1, SpinScoreLe K X β b i
              (fun x q => spinActionMain K i (1 + Real.log (B i)) (b i) (κ i) x q +
                spinActionTranslate (R i) x q) p (Cscore p * (b i) ^ (-M - 5))) ∧
        ∀ k ≤ N, ∃ D : SpinPredictionData n l K.grid b k,
          ∀ j, k ≤ j → j ≤ N → b₀ ≤ B j →
            (∀ m < j - k, let aux := fun m =>
              let i := k + m
              spinLevelLaw L K i (O i) (κ i) (b i) (1 + Real.log (B i)) c₀ (R i) 1
            SpinNextTest C D aux m) ∧
            SpinPredictionTests C B j A' K' D ∧
            ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
              let X := rectChain t w
              X.IsAdmitted K.grid s A j →
              LocMargin L N j (t 0) (w 0) (B j) Pper →
              ∀ p ≥ 1, Bmom p ≤ B j → SpinPredictionMoments C B j β p M (Cmom p) X D

/-- The pointwise clauses pass from a depth to every smaller one. Only the moments on a period
which admits the smaller depth alone are new in the depth-free statement. -/
theorem SpinPredictionTests.mono {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {B : ℕ → ℝ} {j j' : ℕ} (hj : j' ≤ j)
    {A : ℝ} {K : ℕ} {D : SpinPredictionData n l g b k}
    (h : SpinPredictionTests C B j A K D) : SpinPredictionTests C B j' A K D := by
  intro m hm x
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h m (by omega) x
  exact ⟨h1, h2, h3, h4, fun hm' => h5 (by omega), h6⟩

end

end SigmaModel

