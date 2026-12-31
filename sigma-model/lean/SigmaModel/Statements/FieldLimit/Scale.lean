module

public import SigmaModel.Defs.FieldLimit.Basic
public import SigmaModel.Statements.Mass.Periods
public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Statements.Loc.Rectangle

/-! # x.s1719.field-scale, e.field.transfer (L7883–L7911) -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- x.s1719.field-scale (L7883–L7888). Use `isRemaining_unique`,
`exists_isRemaining` and the floor bounds. The stiffness sequence is only
specified on the grid through `gridTop`. -/
def FieldScale.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ), 2 ≤ L → ∀ H : ℝ, 2 ≤ H →
    ∀ (β r B : ℝ), H ≤ B → IsRemaining n β r B →
      let k := fieldLevel L r B
      let m := fieldSide L r B
      k ≤ gridTop n L H β ∧ fieldMin r B ≤ m ∧ m < L * fieldMin r B ∧
      ∃ b, IsRemaining n β ((L : ℝ) ^ k) b ∧
        logLength n b - logLength n B = Real.log m ∧
        B ≤ b ∧ b - B ≤ C * Real.log (2 * m) ∧ m ≤ L * b ^ (1 / 6 : ℝ)

/-- x.s1719.field-scale (L7906–L7908), the level of the common ancestor.
Use `FieldScale.Stmt` and `PointSquare.Stmt`; the latter provides the larger
square for every prescribed margin. -/
def FieldAncestor.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 4 ≤ L → IsDyadic L → ∀ H : ℝ, 2 ≤ H →
    ∃ C B₀ : ℝ, 0 < C ∧ H ≤ B₀ ∧ ∀ (β r B : ℝ), B₀ ≤ B → IsRemaining n β r B →
      let k := fieldLevel L r B
      let m := fieldSide L r B
      let j := k + ⌈Real.log (100 * m ^ 2) / Real.log L⌉₊
      j ≤ gridTop n L H β ∧ 100 * m ^ 2 ≤ (L : ℝ) ^ (j - k) ∧
        ∃ b b', IsRemaining n β ((L : ℝ) ^ k) b ∧
          IsRemaining n β ((L : ℝ) ^ j) b' ∧
          b - b' ≤ C * Real.log (2 * m) ∧ (j - k : ℝ) ≤ 2 * b' ^ (2 / 3 : ℝ)

/-- e.field.transfer (L7906–L7911, L8082). Use `CountWindow.Stmt` and
`MassSides.Stmt` on the same lifted square including the exterior layer.
The Borel test can be a conditional norm by `PointDualTransport.Stmt`. -/
def FieldTransfer.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ β₀ C : ℝ, 0 < β₀ ∧ 0 < C ∧
    ∀ (β : ℝ), β₀ ≤ β → ∀ (R P : ℕ) [NeZero R] [NeZero P],
      3 ≤ R → 3 ≤ P → a * rBeta n β ≤ R →
      IsDyadic P → (R : ℝ) / Real.sqrt 2 ≤ P → (P : ℝ) ≤ Real.sqrt 2 * R →
      ∀ (o : Site 0 0) (s : ℕ), 4 * s ≤ R →
      ∀ (F : Config (square o s) n → ℝ) (p : ℝ), Measurable F → 1 ≤ p →
        let g := fun (T : ℕ) => massRead (t := T) (w := T) Subtype.val F
        eLpNorm (g R) (ENNReal.ofReal p) (torusLaw β R R n) ≤
          ENNReal.ofReal C * eLpNorm (g P) (ENNReal.ofReal (4 * p)) (torusLaw β P P n)

/-- e.field.transfer (L7908–L7911), fill the pressure hypothesis of the two-side comparison. -/
theorem fieldTransfer_of (pressure : LocPressureExists.Stmt) (window : CountWindow.Stmt)
    (sides : MassSides.Stmt) : FieldTransfer.Stmt := by
  intro n hn a ha
  obtain ⟨C₀, β₀, hC₀, hβ₀, hwin⟩ := window n hn a ha
  obtain ⟨C, hC, hsides⟩ := sides C₀ hC₀.le
  refine ⟨β₀, C, hβ₀, hC, ?_⟩
  intro β hβ R P _ _ hR hP hRa hdyadic hlo hhi o s hsize F p hF hp
  obtain ⟨ψ, hψ⟩ := pressure n hn β (hβ₀.trans_le hβ)
  obtain ⟨_, hw⟩ := hwin β ψ hβ hψ R hRa
  exact (hsides n hn β ψ (hβ₀.trans_le hβ) hψ R P hR hP hdyadic hlo hhi
    (fun t w _ _ _ _ h₁ h₂ h₃ h₄ => hw t w h₁ h₂ h₃ h₄) o s hsize F hF p hp).1

/-- x.s1719.field-scale (L7906–L7908), place the field origin inside the
common ancestor and the ancestor inside the middle half of a larger square.
`FieldAncestor.Stmt` and `PointSquare.Stmt` give the sides. Both the dyadic
period and the side of the larger square are powers of two.
The margin (e.loc.margin) of order `Pper` holds at every level through the
ancestor; `LocPrefixExtension.Stmt` then provides the observation prefix.
The stiffness at the box level (J) comes from the half-stiffness bound of
`PointSquare.Stmt` and the logarithmic loss of `FieldAncestor.Stmt`. -/
def FieldPatch.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 4 ≤ L → IsDyadic L → ∀ H a Pper : ℝ, 2 ≤ H → 0 < a → 1 ≤ Pper →
  ∃ B₀ : ℝ, H ≤ B₀ ∧ ∀ (β r B : ℝ), B₀ ≤ B → IsRemaining n β r B →
  ∀ (R : ℕ), 3 ≤ R → a * rBeta n β ≤ R →
    ∃ P : ℕ, 3 ≤ P ∧ IsDyadic P ∧ (R : ℝ) / Real.sqrt 2 ≤ P ∧ (P : ℝ) ≤ Real.sqrt 2 * R ∧
    let k := fieldLevel L r B
    let m := fieldSide L r B
    let j := k + ⌈Real.log (100 * m ^ 2) / Real.log L⌉₊
    ∃ (J : ℕ) (a₀ o : Lattice), j < J ∧ J ≤ gridTop n L H β ∧
      (∀ i ≤ j, ∀ b : ℝ, IsRemaining n β ((L : ℝ) ^ i) b →
        LocMarginAt L (gridTop n L H β) i J P P b Pper) ∧
      (∃ bJ : ℝ, IsRemaining n β ((L : ℝ) ^ J) bJ ∧ B / 4 ≤ bJ) ∧
      L ^ J ∣ P ∧ 4 * (L ^ J + 2) ≤ R ∧
      (∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 →
        square (fieldCorner 0 0 (L ^ k) (o + z)) (L ^ k) ⊆
          square (fieldCorner 0 0 (L ^ j) a₀) (L ^ j)) ∧
      square (fieldCorner 0 0 (L ^ j) a₀) (L ^ j) ⊆
        square (fieldCorner 0 0 (L ^ J / 4) (fun _ => 1)) (L ^ J / 2)

end SigmaModel
