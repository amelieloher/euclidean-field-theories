module

public import SigmaModel.Defs.Cost.Path
public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Statements.Spin.Means
public import Mathlib.Analysis.Matrix.Normed

/-!
# l.cost.angles (L4995–L5038)

L5005–L5018 uses `SpinPrediction.Stmt`, `LocChords.Stmt` and the martingale bound.
L5020–L5032 uses `SpinErrorSum.Stmt` and the first moments of the prediction.
L5033–L5038 is matrix algebra and a scalar Taylor bound. The arguments of the norms are
continuous bounded functions of finitely many spins under `TorusChain.locHistoryLaw`.
`SpinMeanSetup.ofRegular` supplies the Spin inputs with the separate strength bound M₀.
The prefix at the admitted length J supplies density availability.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel

/-- L4998, degree one. The descendant need only be a site of the lower level.
The depth h may vanish. `LocPrefixExtension.Stmt` supplies the margin at the upper level. -/
def CostAngleChord.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ q : ℝ, 2 ≤ q →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
    3 ≤ t 0 → 3 ≤ w 0 →
    let X := rectChain t w
    X.IsAdmitted K.grid s A J →
    ∀ (l h : ℕ) (hk : l + h ≤ J), Bmin ≤ B (l + h) →
      LocMargin L s.N (l + h) (t 0) (w 0) (B (l + h)) Pper →
      (h : ℝ) ≤ 2 * B (l + h) ^ (2 / 3 : ℝ) → ∀ x : X.Grp l,
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      eLpNorm (fun v =>
        (v ⟨l, by omega⟩ x : Amb n) -
          v ⟨l + h, Nat.lt_succ_of_le hk⟩ (X.liftAncestor K.grid l h x))
        (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * Real.sqrt (h / B (l + h)))

/-- L4999, degree two. The mean is over one fibre of the wrapped ancestor map.
The factor is the degree-two stiffness amplitude of `SpinPrediction.Stmt`. -/
def CostAngleTensor.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
  ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σpoly →
  ∀ (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
  ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∀ q : ℝ, 2 ≤ q →
  ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
  ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σpoly β M₀ b B Y κ Cfree O ε →
    ∀ (J : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
    3 ≤ t 0 → 3 ≤ w 0 →
    let X := rectChain t w
    X.IsAdmitted K.grid s A J →
    ∀ (l h : ℕ) (hk : l + h ≤ J), Bmin ≤ B (l + h) →
      LocMargin L s.N (l + h) (t 0) (w 0) (B (l + h)) Pper →
      (h : ℝ) ≤ 2 * B (l + h) ^ (2 / 3 : ℝ) → ∀ y : X.Grp (l + h),
      let S := Finset.univ.filter (fun x => X.liftAncestor K.grid l h x = y)
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      let α := B (l + h) / B l
      eLpNorm (fun v =>
        let e : Amb n := v ⟨l + h, Nat.lt_succ_of_le hk⟩ y
        let proj : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec e e
        let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
          let u : Amb n := v ⟨l, by omega⟩ x
          Matrix.vecMulVec u u
        proj * M * proj - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • proj)
        (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * (1 + Real.log (B (l + h))) ^ 2 / B (l + h))

/-- L5001, L5033–L5038, and L5055–L5059. A pointwise bound for all horizontal
rotations, including the random incoming rotations of the path. The bound is given by the
projected second moment and the average chord fourth power. -/
def CostAngleSpeed.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 2 ≤ a → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] [Nonempty ι], ∀ (e : Sph n) (v : ι → Sph n)
      (α : ℝ), 1 / 2 ≤ α → α ≤ 1 →
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        A.transpose = -A → FormCalc.horizontalPart e A = A → soNormSq A = 1 →
      let proj : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec (e : Amb n) (e : Amb n)
      let M := (Fintype.card ι : ℝ)⁻¹ • ∑ x, Matrix.vecMulVec (v x : Amb n) (v x : Amb n)
      |(Fintype.card ι : ℝ)⁻¹ *
        (∑ x, (‖Matrix.toEuclideanLin A (v x : Amb n)‖ / Real.sqrt α) ^ a) - 1| ≤
      C * (‖proj * M * proj - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • proj‖ +
        (1 - α) ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ x, ‖(v x : Amb n) - (e : Amb n)‖ ^ 4)

end SigmaModel

