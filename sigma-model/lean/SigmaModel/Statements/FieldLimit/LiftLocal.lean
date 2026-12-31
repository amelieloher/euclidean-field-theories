module

public import SigmaModel.Statements.FieldLimit.Lift
public import SigmaModel.Statements.Lift.One
public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Statements.Mob.Residual

/-! # e.field.lift and e.field.score (L7993–L8034, L8051–L8059) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal Matrix

namespace SigmaModel

/-- e.field.lift (L8014–L8023), project the infinite-radius residual on the cell.
The exterior rotation is formed with the averaged right-neighbour observation.
Use `MobResidual.Stmt`, the Gram estimate and conditional Hölder.
The coefficient is measurable and exterior by the forward block law. -/
def FieldLiftCellResidual.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ p : ℝ, 2 < p → ∃ C : ℝ, 0 < C ∧
    ∀ (L R : ℕ) [NeZero L] [NeZero R], 3 ≤ R →
    ∀ (j : ℕ), 2 * L ^ j ≤ R →
    ∀ (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ) (a : Site R R) (h₀ D : ℝ),
      0 < β → 1 ≤ B j → 0 < h₀ → 0 ≤ D →
      let μ := torusLaw β R R n
      let Q := square a (L ^ j)
      let δ := D * (B j) ^ (-(1 / 3 : ℝ))
      MobCostDirectionBounds (n := n) (L := L) ρ c β B j a (2 * p) δ →
      MobTraceEnvelope (n := n) β (B j) a (L ^ j) h₀ (2 * p) δ →
      ∀ (u : Amb n), ‖u‖ = 1 → ∀ (V : Config (Site R R) n → Amb n),
        Measurable V → (∀ η, ‖V η‖ ≤ 1) →
        (∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → V η = V η') →
        eLpNorm (fun η => V η - mobRightDir a (L ^ j) η) (ENNReal.ofReal (2 * p)) μ ≤
          ENNReal.ofReal (D / Real.sqrt (B j)) →
        let U := fun (q : Config (Site R R) n) => FormCalc.rotArr (fun _ => (1 : ℝ))
          (fun _ => Matrix.vecMulVec u (V q) - Matrix.vecMulVec (V q) u) q
        let F := fun q : (Q → Amb n) => inner ℝ u (mobBoxDirection (L := L) ρ c B j a q)
        let t := Real.sqrt (B j / β * Q.card)
        eLpNorm (fun η => ‖t⁻¹ • pointProjection β Q U η - t • FormCalc.cls (condLaw β Q η)
          (fun q I => fderiv ℝ F (ambient q) (FormCalc.frame q (I 0)))‖)
            (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * (1 + D) * (B j) ^ (-(1 / 6 : ℝ)))

/-- e.field.lift (L7993–L7998, L7999–L8034) on the comparison period.
Use `RegularSetup.liftRegularHistory` with an admitted prefix.
`LiftGradient.Stmt`, `LiftCopyGradient.Stmt`, `PointProjectCopy.Stmt` and
`FieldLiftScaleSum.Stmt` bound the telescoping copy difference. `FieldLiftCellResidual.Stmt` and
`FieldLiftCellSum.Stmt` control the final comparison on disjoint cells, with
`MobDirectionGram.Stmt`, `MobDirectionCloseness.Stmt` and `CostTraceRate.Stmt`.
`CostTraceFactorTwo.Stmt` gives the past costs through the box level `j`.
`LiftOneRange.Stmt` and `LiftCopySupport.Stmt` keep the lifted and copied
supports inside the comparison box, with the collar `pad`; the same
forward averaging and explicit conditional law give measurable fibre norms. -/
def FieldLiftLocal.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P Dlog M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (d : ℕ → ℕ) (c₁ C₁ : ℝ), 0 < c₁ → c₁ ≤ C₁ →
    ∃ c₀ > (0 : ℝ), ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ) (ζ h : E2 → ℝ),
      IsMobMollifier ρ → IsFieldCutoff ζ → IsAnchorWeight h →
    ∀ p : ℝ, 2 < p → ∃ Jmin : ℕ, ∀ Jorder ≥ Jmin, ∀ Cjet : ℕ → ℝ,
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β r B : ℝ) (b S : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (J : ℕ) (T : ℕ → ℕ) [∀ j, NeZero (T j)],
    let s : StepScales n := ⟨L, H, P, Dlog, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b S Y κ Cf O ε →
    IsRemaining n β r B → B₀ ≤ B →
    let k := fieldLevel L r B
    let m := fieldSide L r B
    LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b S Y T T J k →
    ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ Ag F σ A d c₁ C₁ Jorder k Cjet b κ Cf →
    ∀ (o : Lattice) (a : Site (T 0) (T 0)) (j : ℕ), B₀ ≤ S j →
      LocMarginAt L s.N k j (T 0) (T 0) (S k) Pper →
    ∀ (f : E2 → ℝ) (u : Amb n), ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) →
      ‖u‖ = 1 →
      let X := rectChain T T
      let Q := square a (L ^ j)
      let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      let R := X.fieldRotation (J := k) ⟨k, Nat.lt_succ_self k⟩ o w u
      let U := X.pointLifted K.grid b (fun q => X.pointLiftedArray D q 0 k (Nat.zero_le _)) R
      let shift := fieldCorner (T 0) (T 0) (L ^ k) o
      let G := fun q : Site (T 0) (T 0) → Amb n =>
        inner ℝ u (fieldSmoothAmbient (L := L) ρ c S k m ζ h f (fun x => q (shift + x)))
      let pad : ℕ := L ^ k * (20 + ⌈C * Real.log (2 + S k) ^ 18⌉₊)
      (∀ z, w z ≠ 0 → square (fieldCorner (T 0) (T 0) (L ^ k) (o + z)) (L ^ k) ⊆
        square (a + ((pad : ZMod (T 0)), (pad : ZMod (T 0)))) (L ^ j - 2 * pad)) →
      let μ := torusLaw β (T 0) (T 0) n
      (∀ q x, x ∉ Q → U q x = 0) ∧
      eLpNorm (fun η => ‖Real.sqrt (pointTime β r) • FormCalc.boxCls β Q (fieldGradient G) η -
        (m / ((L : ℝ) ^ k * Real.sqrt (S k / β))) •
          pointProjection β Q (fun q => FormCalc.oneArr fun x i => U q x i) η‖)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C / m) * fieldJet 4 f

/-- e.field.score (L8051–L8055), sum the transport error at the stopped level.
Use `LiftProductError.Stmt` on a longer available history with the comparison
constant `M₀` from `RegularSetupExists.Stmt`, then apply
`LocHistoryRestriction.Stmt` to restrict it to level `k`. The explicit product
and defect read only the levels through `k`. The rotation coefficients are
bounded by the absolute cell masses. The likelihood kernel supplies
integrable and measurable forward hats by `LiftHistory.Stmt`. The lift coefficients
are smooth, as `LiftOneSmooth.Stmt` gives them: the divergence of a sum of columns is
the sum of their divergences only for differentiable columns. -/
def FieldScoreTransport.Stmt : Prop :=
  ∀ (n L R k : ℕ) [NeZero L] [NeZero R], 3 ≤ n → 3 ≤ R →
    ∀ (T : ℕ → ℕ) [∀ j, NeZero (T j)], T 0 = R →
    ∀ (g : ℕ → StepGrid) (b B : ℕ → ℝ) (β p C : ℝ),
      0 < β → 2 < p → 0 ≤ C → (∀ i ≤ k, 0 < B i) →
    let X := rectChain T T
    let ν := X.locHistoryLaw (n := n) g b β k
    ∀ (D : ℕ → LiftStepData n L),
      (∀ i < k, LiftSmoothKernel ((D i).kernel X i)) →
      (∀ (i : Fin k) (α : LiftLabel (X.Grp k) n),
        let v := fun q : X.LocHistory k n =>
          X.pointLiftedArray D q (i.val + 1) k (by omega) (Pi.single α 1)
        let e := X.liftHistoryError D g b β i v
        MemLp e (ENNReal.ofReal p) ν ∧
          eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C * (B i)⁻¹ ^ 4)) →
    ∀ (o : Lattice) (w : Lattice →₀ ℝ) (u : Amb n), ‖u‖ ≤ 1 →
      let A := X.fieldRotation (J := k) ⟨k, Nat.lt_succ_self k⟩ o w u
      let e := X.pointLiftErrors g b β D k le_rfl A
      MemLp e (ENNReal.ofReal p) ν ∧
      eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal
        (2 * (n : ℝ) ^ 2 * C * (∑ z ∈ w.support, |w z|) * ∑ i : Fin k, (B i)⁻¹ ^ 4)

end SigmaModel
