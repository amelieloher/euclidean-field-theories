module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Statements.FormCalc.Score

/-!
# Theorem D at every momentum

t.mob/i (L426–L433, L5568–L5649), t.mob/ii (L426–L433, L5651–L5682),
t.mob/iii (L426–L433, L5684–L5697). The response uses the frozen minimum.
At the box scale, the test function and the rotation are both determined once
the exterior spins, momentum and cutoff have been fixed.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace SigmaModel

noncomputable section

/-- The cutoff parameters used for both response tests, L5571–L5575. -/
def IsMobWaveCutoff (ζ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ζ ∧ Monotone ζ ∧ (∀ x ≤ 2, ζ x = 0) ∧ (∀ x ≥ 6, ζ x = 1)

/-- The observations and geometric conditions common to all local wave estimates.
`B` is the box stiffness and `Bᵣ` is the stiffness at the physical response length.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobLocalWaveStatement
    (claim : ∀ (_n R : ℕ) [NeZero R], ℝ → ℝ → ℝ → ℝ → ℕ → Site R R → Site R R →
      (ℝ → ℝ) → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (m : ℕ), 1 ≤ m →
    ∀ (ζ : ℝ → ℝ), IsMobWaveCutoff ζ →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ (R : ℕ) [NeZero R], IsFullWeakPeriod n L m H β R →
    ∀ (r Bᵣ : ℝ), IsRemaining n β r Bᵣ →
    let J := mobWaveBoxLevel L r Bᵣ
    Bmin ≤ B J → MobRectWindow L s.N J R R (B J) Pper →
    ∀ a k : Site R R, claim n R β r (B J) C (L ^ J) a k ζ

/-- t.mob/i, L5578–L5592. Conditional label energies in the strip of width `8r`.
Inputs `MobMatrix.Stmt`, `MobWaveScales.Stmt` and `FormCalc.CostSub.Stmt`. The
finite-radius minimal pairs are compared in the same conditional Hilbert space by
`Bg.FibreField.Stmt`. The exterior error uses a majorant from those measurable energies. -/
def MobBoundaryCost.Stmt : Prop :=
  open Classical in
  MobLocalWaveStatement fun n R [_iR : NeZero R] β r B C s a _ _ =>
    let Q := square a s
    let h := r * mobEpsilon B
    MobExteriorBound (n := n) β Q 2 (C * mobEpsilon B) fun η E =>
      let U := FormCalc.boxCls β Q
        (FormCalc.rotArr (fun _ => (1 : ℝ)) fun _ => mobTrialRotation (mobRightDir a s η)) η
      let strip := fun x : Q =>
        ((x.val - a).1.val : ℝ) + 1 ≤ 8 * r ∨
        (s : ℝ) - (x.val - a).1.val ≤ 8 * r ∨
        ((x.val - a).2.val : ℝ) + 1 ≤ 8 * r ∨
        (s : ℝ) - (x.val - a).2.val ≤ 8 * r
      (∑ x ∈ Finset.univ.filter strip,
        FormCalc.labelCost (fun _ => h / Real.sqrt β) U x) ≤
          (B / β) * (s : ℝ) ^ 2 * E

/-- t.mob/i, L5593–L5596. Inputs `MobBoundaryCost.Stmt`, `MobMatrix.Stmt`,
`FormCalc.MobScore.Stmt` and `Bg.FibreField.Stmt`. The latter supplies the
conditional label energies. The divergence resolvent is the scalar form resolvent;
the score is a conditional (L²) class given by the adjoint relation. -/
def MobWaveScore.Stmt : Prop :=
  MobLocalWaveStatement fun n R [_iR : NeZero R] β r B C s a k ζ =>
    let Q := square a s
    let t := B / β
    let z := β / r ^ 2
    let u := r ^ 2 * torusSymbol k
    let h := r * mobEpsilon B
    let α := (Real.sqrt (1 + u))⁻¹
    let g := fun x => (α * mobWaveCutoff ζ a s r x : ℝ) • mobWaveProfile k s x
    MobExteriorBound (n := n) β Q 2 (C * mobEpsilon B) fun η E =>
      let ν := condLaw β Q η
      let e := mobRightDir a s η
      let A := mobTrialRotation e
      let V := FormCalc.boxCls β Q (FormCalc.rotArr g fun _ => A) η
      ∃ S : FormCalc.FormSp ℂ ν 0,
        Bg.GraphAdjoint (FormCalc.extGraph ℂ ν (fun _ => 1) 0) V S ∧
        let Y := FormCalc.minPair (FormCalc.extGraph ℂ ν (fun _ => h / Real.sqrt β) 0) S
        RCLike.re ⟪S, Y.fst⟫_ℂ / (z * t) ≤
          α ^ 2 * u * ‖Matrix.toEuclideanLin A e‖ ^ 2 + E

/-- t.mob/i, L5598–L5631. Inputs `MobWaveScore.Stmt`, the four `MobTrials.Stmt`
bounds on the common trial, `FormCalc.ResponseForms.Stmt` and `FormCalc.HodgeDifference.Stmt` on
gradients. `MobExteriorBound` supplies a finite moment and a measurable exterior error. -/
def MobConditionalLower.Stmt : Prop :=
  MobLocalWaveStatement fun n R [_iR : NeZero R] β r B C s a k _ =>
    let Q := square a s
    let z := β / r ^ 2
    let θ := mobilityScale n β B
    MobExteriorBound (n := n) β Q 2 (C * mobEpsilon B) fun η E =>
      let e := mobRightDir a s η
      let aSq := ‖Matrix.toEuclideanLin (mobTrialRotation e) e‖ ^ 2
      θ * (aSq / (1 + r ^ 2 * torusSymbol k) - E) ≤
        responseMin (condLaw β Q η) (mobTrialWave Q (mobWaveProfile k s)) z

/-- t.mob/ii, L5651–L5665, the commutator test and its variance.
Inputs `MobWaveScales.Stmt` and `SpinVariance.Stmt` on finitely supported
zero-sum profiles. The variance test is continuous and bounded on the finite spin product.
The positive Laplacian is taken after the cutoff, so all differences are well defined. -/
def MobUpperProfile.Stmt : Prop :=
  MobLocalWaveStatement fun n R [_iR : NeZero R] β r B₀ C s a k ζ =>
    let Q := square a s
    let αSq := (1 + r ^ 2 * torusSymbol k)⁻¹
    let g := fun x => (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile k s x
    let b := fun x => ((αSq * r ^ 2 : ℝ) : ℂ) * mobWaveLaplacian g x
    let c := g - b
    let X := fun q : Config (Site R R) n =>
      ∑ x, b x * (firstCoord (q x : Amb n) : ℂ)
    Function.support b ⊆ Q ∧ Function.support c ⊆ Q ∧ (∑ x, b x) = 0 ∧
    MobProfileBound Q r C s c ∧
    |(∑ x, ‖c x‖ ^ 2) - αSq ^ 2| ≤ C * mobEpsilon B₀ ∧
    |(β / r ^ 2) / mobilityScale n β B₀ * (∫ q, ‖X q‖ ^ 2 ∂torusLaw β R R n) -
      (((n : ℝ) - 1) / n) * αSq ^ 2 * r ^ 2 * torusSymbol k| ≤ C * mobEpsilon B₀

/-- t.mob/ii, L5666–L5669. Uses `MobUpperProfile.Stmt`, the value and
gradient trial estimates and `Bg.CondTower.Stmt`. The global trial is smooth
and bounded on a finite spin product. -/
def MobCutoffUpper.Stmt : Prop :=
  MobLocalWaveStatement fun n R [_iR : NeZero R] β r B C s a k ζ =>
    let g := fun x => (mobWaveCutoff ζ a s r x : ℂ) * mobWaveProfile k s x
    let X := fun q : Config (Site R R) n => ∑ x, g x * (firstCoord (q x : Amb n) : ℂ)
    responseMin (torusLaw β R R n) X (β / r ^ 2) / mobilityScale n β B ≤
      (((n : ℝ) - 1) / n) / (1 + r ^ 2 * torusSymbol k) + C * mobEpsilon B

/-- The common quantifier order of the three contributions to Theorem D.
The threshold at the response level may depend on `H` and `mStar`, as in the corrected statement. -/
def MobFullPeriodStatement
    (claim : ∀ (_n R : ℕ) [NeZero R], ℝ → ℝ → ℝ → ℝ → Site R R → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsDyadic L →
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ mStar : ℕ, m₀ ≤ mStar →
    ∃ C B₀ : ℝ, 0 ≤ C ∧ 1 ≤ B₀ ∧ ∀ β : ℝ, H ≤ β →
    ∀ (R : ℕ) [NeZero R], IsFullWeakPeriod n L mStar H β R →
    ∀ r : ℝ, 1 ≤ r → r ≤ (L : ℝ) ^ gridTop n L H β →
    ∀ B, IsRemaining n β ((L : ℝ) ^ ⌊Real.logb L r⌋₊) B → B₀ ≤ B →
    ∀ k : Site R R, claim n R β r B C k

/-- t.mob/i, L5633–L5649 and the scale comparison in L5682. Inputs the local lower
bound, `RegularSetupExists.Stmt`, `FormCalc.ResponseAdditive.Stmt` and `MobWaveScales.Stmt`.
All conditional errors are averaged under the full law. -/
def MobResponseLower.Stmt : Prop :=
  MobConditionalLower.Stmt → MobFullPeriodStatement fun n R [_iR : NeZero R] β r B C k =>
    1 / (1 + r ^ 2 * torusSymbol k) -
      responseMin (torusLaw β R R n) (spinWave k) (β / r ^ 2) / mobilityScale n β B ≤
    C * mobEpsilon B

/-- t.mob/ii, L5671–L5682. Inputs the cutoff upper bound, `RegularSetupExists.Stmt`,
`FormCalc.CutoffFamily.Stmt` and `Bg.FormCore.Stmt`.
The sum over translates is finite and the response is given by the closed form. -/
def MobResponseUpper.Stmt : Prop :=
  MobCutoffUpper.Stmt → MobFullPeriodStatement fun n R [_iR : NeZero R] β r B C k =>
    responseMin (torusLaw β R R n) (spinWave k) (β / r ^ 2) / mobilityScale n β B -
      1 / (1 + r ^ 2 * torusSymbol k) ≤ C * mobEpsilon B

/-- t.mob/iii, L5684–L5697. Inputs the two response bounds and the reciprocal relation
`FormCalc.ResponseReciprocal.Stmt` and `RegularSetupExists.Stmt`. The comparison at twice the
observation length uses `MobWaveScales.Stmt`, which supplies its stiffness and domain.
The spin wave and its derivative are in (L²) on the finite torus. -/
def MobZeroMomentum.Stmt : Prop :=
  MobConditionalLower.Stmt → MobResponseLower.Stmt → MobCutoffUpper.Stmt →
  MobResponseUpper.Stmt → MobFullPeriodStatement fun n R [_iR : NeZero R] β r B C _ =>
    |mobilityMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) / mobilityScale n β B - 1| ≤
      C * mobEpsilon B

end

end SigmaModel
