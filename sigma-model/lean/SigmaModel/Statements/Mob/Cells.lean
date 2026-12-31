module

public import SigmaModel.Statements.Mob.Direction

/-!
# Mean identities and observed directions

x.s1213.mean (L5152–L5156, nesting L5261) and p.mob.direction/i
(L5273, proof L5282). The exact nesting identity also applies to finite plane cells.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- x.s1213.mean. Child cells partition their parent even when the embedded cell wraps.
The plane uses period zero. The inverse spin amplitudes are used only at positive values. -/
def MobMeanNested.Stmt : Prop :=
  ∀ (n t w s d : ℕ), 0 < s → 0 < d →
    (t = 0 ∨ s * d ≤ t) → (w = 0 ∨ s * d ≤ w) →
    ∀ (a : Site t w) (u v : ℝ), 0 < u → 0 < v → ∀ q : Config (Site t w) n,
      mobAverage a s d (fun a' => mobMean u (square a' s) q) =
        (v / u) • mobMean v (square a (s * d)) q

/-- p.mob.direction/i, comparison with the observed spin (L5273 and L5282).
Uses `SpinMeanCloseness.Stmt` and `LocHistoryMarginals.Stmt`. The observation and the
microscopic mean are on the same history, even for a singleton. The evaluation
maps and the zero convention of `meanDir` are Borel.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobObservedDirection.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ j ≤ s.N, Bmin ≤ B j → ∀ (t w : ℕ) [NeZero t] [NeZero w],
      MobRectWindow L s.N j (towerSide L t j 0) (towerSide L w j 0) (B j) Pper →
      let X := rectChain (towerSide L t j) (towerSide L w j)
      ∀ a : X.Grp j,
        let corner := (((L ^ j * a.1.val : ℕ) : ZMod (towerSide L t j 0)),
          ((L ^ j * a.2.val : ℕ) : ZMod (towerSide L w j 0)))
        let μ := X.locHistoryLaw (n := n) K.grid b β j
        eLpNorm (fun q => meanDir (q ⟨0, by omega⟩) (square corner (L ^ j)) -
          (q ⟨j, Nat.lt_succ_self j⟩ a : Amb n))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C / Real.sqrt (B j))

end SigmaModel
