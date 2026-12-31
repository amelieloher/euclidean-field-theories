module

public import SigmaModel.Defs.Lift.Square
public import SigmaModel.Statements.Obs.Trace

/-!
# Spatial square function: free matrices

l.lift.square/pred and e.lift.bands, L4170–L4211.
Input: `Prediction`, `TraceRows`, and the third-difference estimates of l.step.spatial.
These bounds concern bulk kernels and their folds. There is no spin-law hypothesis.
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

/-- l.lift.square/pred, bulk zero-mass and zero-first-moment rows (L4184–L4188).
The weight is the one in `TraceRows`; the decay rate can be reduced before taking L large. -/
def LiftRowCancellation.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (c₀ B : ℝ) (L₀ : ℕ), 0 < c₀ ∧ 0 < B ∧
    ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 1 ≤ L → L₀ ≤ L →
      let g := ordinaryGrid φ L
      g.IsRegular A → ∀ κ C, IsForm F κ → g.IsCovariance κ C →
        ∀ (z : Lattice) (f : Lattice → ℝ) (t : ℝ), StarLe c z f t → HasSum f 0 →
          (∀ μ : Fin 2, HasSum (fun x => f x * ((x μ : ℝ) - z μ)) 0) →
          let r := fun Y => ∑' x, f x * g.pred C x Y
          StarLe c (g.index z) r (B * t / (L : ℝ) ^ 2) ∧ HasSum r 0 ∧
            ∀ μ : Fin 2, HasSum (fun Y => r Y * ((Y μ : ℝ) - g.index z μ)) 0

/-- l.lift.square/pred, gradient rows on the plane (L4189–L4194).
The reference difference and gradient row have the same first moment. -/
def LiftGradRows.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (c B : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < B ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 1 ≤ L → L₀ ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      (g 0).IsRegular A → ∀ κ C, (∀ j, IsForm F (κ j)) → IsFreeTower g κ C →
      ∀ (i m : ℕ) (x : Lattice) (μ : Fin 2),
        StarLe c (ancestor g i x m)
          (fun Y => latticeDiff [μ] (fun y => predChain g C i m y Y) x)
          (B / (L : ℝ) ^ m)

/-- l.lift.square/pred, folded prediction and edge factorization (L4184–L4194).
The signed edge matrix is a telescoping of site differences to the ancestor.
Rates zero here give the unweighted row and column bounds used by Schur. -/
def LiftPredMatrices.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (B : ℝ) (L₀ : ℕ), 0 < B ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 1 ≤ L → L₀ ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      (g 0).IsRegular A → ∀ κ C, (∀ j, IsForm F (κ j)) → IsFreeTower g κ C →
      ∀ (i m : ℕ) (X : TorusChain), X.IsCompatible g (i + m) →
        let s := (L : ℝ) ^ m
        KernelLe (fun _ _ => 0) 0 (X.liftPred g C i m) B (B * s ^ 2) ∧
        ∃ R : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i + m))) ℝ,
          X.liftGradPred g C i m = R * Matrix.of (gradKer (X.per (i + m)).step) ∧
          KernelLe (fun _ _ => 0) 0 R (B / s) (B * s)

/-- e.lift.bands, coarse averaging (L4196–L4205). A face row has mass of order
`L⁻ʰ`; the paired column has mass of order `Lʲ` even after wrapping. -/
def LiftBandCoarseMatrices.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (B : ℝ) (L₀ : ℕ), 0 < B ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 1 ≤ L → L₀ ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      (g 0).IsRegular A → ∀ κ C, (∀ j, IsForm F (κ j)) → IsFreeTower g κ C →
      ∀ (i k h j : ℕ) (X : TorusChain), j ≤ h → h ≤ k → X.IsCompatible g (i + k) →
        KernelLe (fun _ _ => 0) 0 (X.liftBand g i k h * X.liftGradPred g C i j)
          (B / (L : ℝ) ^ h) (B * (L : ℝ) ^ j)

/-- e.lift.bands, fine averaging (L4207–L4211). The cancelled row is centered
at the level-`j` ancestor of the cell. Inputs: `LiftRowCancellation`, `LiftGradRows`. -/
def LiftBandFineMatrices.Stmt : Prop :=
  ∀ (A : ℕ → ℝ) (F : FormClass), ∃ (B ε : ℝ) (L₀ : ℕ), 0 < B ∧ 0 < ε ∧
    ∀ (φ : ℝ → ℝ) (L : ℕ), IsBump φ → 1 ≤ L → L₀ ≤ L →
      let g := fun _ : ℕ => ordinaryGrid φ L
      (g 0).IsRegular A → ∀ κ C, (∀ j, IsForm F (κ j)) → IsFreeTower g κ C →
      ∀ (i k h j : ℕ) (X : TorusChain), h < j → j ≤ k → X.IsCompatible g (i + k) →
        let s := (L : ℝ) ^ j
        let d := (L : ℝ) ^ (-ε * (j - h - 1 : ℕ))
        KernelLe (fun _ _ => 0) 0 (X.liftBand g i k h * X.liftGradPred g C i j)
          (B / s * d) (B * s * d)

end SigmaModel

