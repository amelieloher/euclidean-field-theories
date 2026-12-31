module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Statements.Point.Return

/-! # e.field.lift and e.field.score (L7993–L8059) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace SigmaModel

/-- e.field.lift (L7999–L8012), the numerical bound in the copy telescope.
The mixed `L^q(ell^2)` derivative bound is inserted after
`PointProjectCopy.Stmt` and `LiftCopyGradient.Stmt`. The empty sum is allowed. -/
def FieldLiftScaleSum.Stmt : Prop :=
  ∀ (A q : ℝ), 0 ≤ A → 0 < q → q < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (k L : ℕ) (m b : ℝ) (B : ℕ → ℝ), 1 ≤ m → 1 ≤ b → m ≤ L * b ^ (1 / 6 : ℝ) →
      B k = b → (∀ i ≤ k, 0 < B i ∧ B i ≤ b + A * (k - i : ℝ)) →
      m * (m⁻¹ ^ 2 + m⁻¹ / Real.sqrt b) *
        (∑ i ∈ Finset.range k, Real.sqrt (B i / b) * q ^ (k - i - 1)) ≤ C * (1 + L) / m

/-- e.field.lift (L8004–L8012), inserting the copy and then replacing it by the neighbour copy.
The generic input fields are the hats from `TorusChain.pointLifted`. Decomposing
their difference uses `PointProjectLift.Stmt`. The finite norms of both differences
are asserted by its telescope estimates. -/
def FieldLiftCopy.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R] (β T c p : ℝ) (Q : Finset (Site R R)),
    0 ≤ T → 0 ≤ c → 2 < p →
    let μ := torusLaw β R R n
    ∀ (D U V W : Config (Site R R) n → FormCalc.Idx (Site R R) n 1 → ℝ),
      (∀ H ∈ ({D, U, V, W} : Set _), Measurable H ∧
        ∀ η, MemLp (fun q => FormCalc.arr (FormCalc.boxArr Q H η q)) 2 (condLaw β Q η)) →
      ∀ (d e f : ℝ), 0 ≤ d → 0 ≤ e → 0 ≤ f →
        eLpNorm (pointProjectionNorm β Q (fun q I => U q I - V q I))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal d →
        eLpNorm (pointProjectionNorm β Q (fun q I => V q I - W q I))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal e →
        eLpNorm (fun η => ‖Real.sqrt T • FormCalc.boxCls β Q D η -
          c • pointProjection β Q W η‖) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal f →
        eLpNorm (fun η => ‖Real.sqrt T • FormCalc.boxCls β Q D η -
          c • pointProjection β Q U η‖) (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal (f + c * (d + e))

/-- e.field.lift (L8019–L8033). Each cell error is extended by zero before
projecting in the outer box. The cell projections arise from
`MobResidual.Stmt` at infinity. In the application, Fubini and
`Bg.FibreField.Stmt` give the measurable conditional norms.
The same lemma covers the empty family at level zero. -/
def FieldLiftCellSum.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R] (β p : ℝ), 0 < β → 2 ≤ p →
    let μ := torusLaw β R R n
    ∀ (ι : Type) [Fintype ι] (Q : Finset (Site R R)) (Z : ι → Finset (Site R R)),
      (∀ i, Z i ⊆ Q) → Pairwise (fun i j => Disjoint (Z i) (Z j)) →
    ∀ (w : ι → ℝ) (U : ι → Config (Site R R) n → FormCalc.Idx (Site R R) n 1 → ℝ),
      (∀ i, Measurable (U i) ∧
        (∀ q x, x ∉ Z i → ∀ j, U i q (fun _ => (x, j)) = 0) ∧
        MemLp (fun q => FormCalc.arr (FormCalc.boxArr Q (U i) q (Q.restrict q))) 2 μ) →
      ∀ (A : ι → ℝ), (∀ i, 0 ≤ A i ∧
        eLpNorm (fun η => ‖FormCalc.boxCls β (Z i) (U i) η‖)
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A i)) →
      eLpNorm (pointProjectionNorm β Q (fun q I => ∑ i, w i * U i q I))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Real.sqrt (∑ i, w i ^ 2 * A i ^ 2))

/-- e.field.score (L8051–L8059). The conditional weak identity is
`PointWeakIdentity`, obtained by `PointAdjointTelescope.Stmt` and
`PointWeak.Stmt`. The supplied functions are the averaged score and its transport
error. `PointDual.Stmt` and conditional Fubini justify the measurable norm
and the use of every smooth unit-energy test on the same fibre. -/
def FieldScorePairing.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β r p c : ℝ),
    0 < β → 0 < r → 2 < p → 0 ≤ c →
    let μ := torusLaw β R R n
    let T := pointTime β r
    ∀ (Q : Finset (Site R R)) (F : (Site R R → Amb n) → ℝ)
      (AF S E : Config (Site R R) n → ℝ) (U : Config (Site R R) n → Site R R → Amb n),
      ContDiff ℝ (⊤ : ℕ∞) F → Measurable AF → Measurable S → Measurable E → Measurable U →
      MemLp AF 2 μ → MemLp S 2 μ → MemLp E 2 μ → MemLp U 2 μ →
      PointWeakIdentity β Q μ S E U →
      (∀ᵐ η ∂μ, ∀ G : LocalFun Q n,
        (∫ q, (AF (glue Q q η) : ℂ) * G.val q ∂condLaw β Q η) =
          T * (∫ q, ∑ x : Q, ∑ j, (fieldGradient F (glue Q q η)
            (fun _ => (x, j)) : ℂ) * G.grad q x j ∂condLaw β Q η)) →
      let D := fun η => ‖Real.sqrt T • FormCalc.boxCls β Q (fieldGradient F) η -
        c • pointProjection β Q (fun q => FormCalc.oneArr (fun x j => U q x j)) η‖
      ∀ d e : ℝ, 0 ≤ d → 0 ≤ e →
        eLpNorm D (ENNReal.ofReal p) μ ≤ ENNReal.ofReal d →
        eLpNorm (fun η => (eLpNorm (fun q => E (glue Q q η)) 2 (condLaw β Q η)).toReal)
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal e →
        eLpNorm (pointDual β r Q (fun q => WithLp.toLp 2
          (fun _ : Fin 1 => ((AF q - Real.sqrt T * c * S q : ℝ) : ℂ))))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (d + Real.sqrt T * c * e)

end SigmaModel
