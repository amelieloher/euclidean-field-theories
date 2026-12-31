module

public import SigmaModel.Statements.Lift.One

/-!
# One-step gradient majorants and copying

e.lift.gradient, L4151–L4157; l.lift.copy, L4141–L4148 and L4158–L4164;
x.s1011.products, L4138 and L4328–L4332. The deterministic majorants
are covariant under block translations, including wrapped ones.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel

/-- The two deterministic one-step estimates of L4153–L4157, uniform in the spin inputs. -/
def LiftStepMajorized {n : ℕ} (X : TorusChain) (g : StepGrid) (i : ℕ)
    (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (ρ H₀ : ℝ) : Prop :=
  let T := X.per i
  let T' := X.per (i + 1)
  ∃ (J : EdgeOf (X.Grp i) → EdgeOf (X.Grp (i + 1)) → ℝ)
    (H : X.Grp i → EdgeOf (X.Grp (i + 1)) → ℝ),
    (∀ e f, 0 ≤ J e f) ∧ (∀ x f, 0 ≤ H x f) ∧
    (∀ e, ∑ f, J e f ≤ ρ) ∧ (∀ x, ∑ f, H x f ≤ H₀) ∧
    (∀ e f (z : Lattice), J (e.1 + T.proj (g.mat *ᵥ z), e.2) (f.1 + T'.proj z, f.2) = J e f) ∧
    (∀ x f (z : Lattice), H (x + T.proj (g.mat *ᵥ z)) (f.1 + T'.proj z, f.2) = H x f) ∧
    ∀ q V (B : LiftLabel (X.Grp (i + 1)) n → ℝ),
      let du := liftSpatialGrad T.step (fun x (_ : Unit) => liftAtSite (U q V *ᵥ B) x)
      let dB := liftSpatialGrad T'.step (fun y (_ : Unit) => liftAtSite B y)
      (∀ e, ‖du e ()‖ ≤ ∑ f, J e f * ‖dB f ()‖) ∧
      ∀ x, ‖liftAtSite (U q V *ᵥ B) x - liftAtSite B (T.blockOf g T' x)‖ ≤
        ∑ f, H x f * ‖dB f ()‖

/-- e.lift.gradient, L4151–L4157. Inputs: `Prediction`, `LiftOneEdge` and
the translated path telescoping estimate. Fix L before ρ and the inverse order. -/
def LiftGradient.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass),
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
      (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
    ∃ ρ H₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < H₀ ∧
    ∀ (Jorder : ℕ) (Cjet : ℕ → ℝ), ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = Jorder → D.upper = C →
      D.IsLocal φ A F σpoly Bpoly d Cjet →
      (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
      D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
      ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
        LiftStepMajorized X D.grid i (D.kernel X i) ρ H₀

/-- x.s1011.products, parent copying and matrix composition (L4138, L4328–L4332).
The carry in the displayed sum of level indices is the associativity of addition. -/
def LiftProducts.Stmt : Prop :=
  ∀ n : ℕ, ∀ (X : TorusChain)
    (U : ∀ j, Matrix (LiftLabel (X.Grp j) n) (LiftLabel (X.Grp (j + 1)) n) ℝ),
    ∀ i m l : ℕ,
      (X.liftProduct U i m * X.liftProduct U (i + m) l) =
        (X.liftProduct U i (m + l)).submatrix id
          (cast (congrArg (fun j => LiftLabel (X.Grp j) n) (Nat.add_assoc i m l)))

/-- l.lift.copy, row and column majorants (L4158–L4164). This form also supplies
degree-two weights to e.pin.square. The tuple uses ordered labels, and the factor
`L^(2*h*(m+1))` counts fine residues in h labels. -/
def LiftCopyMatrices.Stmt : Prop :=
  ∀ (n : ℕ) (ρ H₀ : ℝ), 0 < ρ → ρ < 1 → 0 < H₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 2 ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      ∀ (X : TorusChain) (i m h : ℕ), h = 1 ∨ h = 2 →
        X.IsCompatible g (i + (m + 1)) →
        ∀ (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j + 1)) n),
        (∀ j ∈ Finset.Ico i (i + (m + 1)), LiftStepMajorized X (g j) j (U j) ρ H₀) →
        ∀ {Ω : Type} (q : ∀ j, Ω → Config (X.Grp j) n),
          let src := Fin h → LiftLabel (X.Grp (i + (m + 1))) n
          let dst := Fin h → LiftLabel (X.Grp i) n
          let V := fun ω j => U j (q j ω) (q (j + 1) ω)
          let full := fun ω => liftDegreeKernel h (X.liftProduct (V ω) i (m + 1))
          let tail := fun ω => liftDegreeKernel h (X.liftTailCopy g (V ω) i m)
          ∃ J E : dst → src → ℝ,
            (∀ x y, 0 ≤ J x y ∧ 0 ≤ E x y) ∧
            (∀ ω x y, |full ω x y| ≤ J x y ∧ |full ω x y - tail ω x y| ≤ E x y) ∧
            KernelLe (fun _ _ => 0) 0 J C (C * (L : ℝ) ^ (2 * h * (m + 1))) ∧
            KernelLe (fun _ _ => 0) 0 E (C * ρ ^ m) (C * ρ ^ m * (L : ℝ) ^ (2 * h * (m + 1)))

/-- l.lift.copy, higher moment norm and range-free estimate (L4141–L4148,
L4158–L4164). `LiftCopyMatrices` gives pointwise domination; finite measurable
coefficients and the input moments give the output moments by Schur. -/
def LiftCopyNorms.Stmt : Prop :=
  ∀ (n : ℕ) (ρ H₀ : ℝ), 0 < ρ → ρ < 1 → 0 < H₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 2 ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      ∀ (X : TorusChain) (i m h : ℕ), h = 1 ∨ h = 2 →
        X.IsCompatible g (i + (m + 1)) →
        ∀ (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j + 1)) n),
        (∀ j ∈ Finset.Ico i (i + (m + 1)), LiftStepMajorized X (g j) j (U j) ρ H₀) →
        ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
          (μ : Measure Ω) (p : ℝ) (q : ∀ j, Ω → Config (X.Grp j) n),
          1 ≤ p →
          (∀ j x y, Measurable fun ω => U j (q j ω) (q (j + 1) ω) x y) →
          ∀ (f : (Fin h → LiftLabel (X.Grp (i + (m + 1))) n) → Ω → E),
          (∀ y, MemLp (f y) (ENNReal.ofReal p) μ) →
          let V := fun ω j => U j (q j ω) (q (j + 1) ω)
          let diff := fun x ω => liftKernelAct
            (liftDegreeKernel h (X.liftProduct (V ω) i (m + 1)) -
              liftDegreeKernel h (X.liftTailCopy g (V ω) i m)) f x ω
          (∀ x, MemLp (diff x) (ENNReal.ofReal p) μ) ∧
          Bg.MixedNorm.squareNorm μ p diff ≤ C * ρ ^ m * (L : ℝ) ^ (h * (m + 1)) *
            Bg.MixedNorm.squareNorm μ p f

/-- l.lift.copy, single-label gradient refinement (L4147, L4158–L4162).
The error telescopes from edges of the original coarse array. -/
def LiftCopyGradient.Stmt : Prop :=
  ∀ (n : ℕ) (ρ H₀ : ℝ), 0 < ρ → ρ < 1 → 0 < H₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 2 ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      ∀ (X : TorusChain) (i m : ℕ), X.IsCompatible g (i + (m + 1)) →
        ∀ (U : ∀ j, LiftKernel (X.Grp j) (X.Grp (j + 1)) n),
        (∀ j ∈ Finset.Ico i (i + (m + 1)), LiftStepMajorized X (g j) j (U j) ρ H₀) →
        ∀ {Ω : Type} [MeasurableSpace Ω]
          (μ : Measure Ω) (p : ℝ) (q : ∀ j, Ω → Config (X.Grp j) n),
          1 ≤ p →
          (∀ j x y, Measurable fun ω => U j (q j ω) (q (j + 1) ω) x y) →
          ∀ (f : Ω → LiftLabel (X.Grp (i + (m + 1))) n → ℝ),
          (∀ y, MemLp (fun ω => f ω y) (ENNReal.ofReal p) μ) →
          let V := fun ω j => U j (q j ω) (q (j + 1) ω)
          let diff := fun x ω => liftAtSite
            ((X.liftProduct (V ω) i (m + 1) - X.liftTailCopy g (V ω) i m) *ᵥ f ω) x
          let df := liftSpatialGrad (X.per (i + (m + 1))).step (fun x ω => liftAtSite (f ω) x)
          (∀ x, MemLp (diff x) (ENNReal.ofReal p) μ) ∧
          Bg.MixedNorm.squareNorm μ p diff ≤ C * ρ ^ m * (L : ℝ) ^ (m + 1) *
            Bg.MixedNorm.squareNorm μ p df

/-- l.lift.copy, support of intermediate labels (L4142 and L4164).
The increments r are given in fine units at each step. Multiplying the conclusion
by the length of the last cell gives a bound in microscopic coordinates.
Apply to each segment of a supported path to obtain the intermediate-label claim. -/
def LiftCopySupport.Stmt : Prop :=
  ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 2 ≤ L →
    let g := fun _ : ℕ => ordinaryGrid φ L
    ∀ (X : TorusChain) (i m : ℕ), X.IsCompatible g (i + m) →
      ∀ (r : ℕ → ℝ) (x : ∀ j, X.Grp j),
        (∀ j ∈ Finset.Ico i (i + m), X.liftParentDist (g j) j (x j) (x (j + 1)) ≤ r j) →
        (X.per (i + m)).dist (X.liftAncestor g i m (x i)) (x (i + m)) ≤
          4 + ∑ j ∈ Finset.Ico i (i + m), r j / (L : ℝ) ^ (i + m - j)

end SigmaModel
