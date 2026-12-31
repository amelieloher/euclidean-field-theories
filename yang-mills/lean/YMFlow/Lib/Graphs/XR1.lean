module

public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.Graphs.XR1

Library subject `Graphs`: continuity of the tree gauge and of the rooted variables, with the same
types in several M4–M6 proofs, copied here unchanged except for their namespace.
Sources:

- `YMFlow.M456.Proofs.RootComparisons` (`Basic.lean`: `continuous_treeGauge`, `continuous_rootedField`)
- `YMFlow.M456.Proofs.SeparatedTest` (`Test.lean`: `continuous_hol_rooted`, `continuous_rootedPlaq`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ} {L : ℕ+}

theorem continuous_treeGauge (z : Pt (Torus L)) (r : ℕ) (x : Pt (Torus L)) :
    Continuous fun U : Field (Torus L) (SU N) => torusTreeGauge z r U x := by
  dsimp only [torusTreeGauge]
  split_ifs
  · exact YMFlow.Lib.Graphs.continuous_pathProd _ _
  · exact continuous_const

theorem continuous_rootedField (z : Pt (Torus L)) (r : ℕ) :
    Continuous fun U : Field (Torus L) (SU N) => rootedField z r U := by
  refine continuous_pi fun e => ?_
  simp only [rootedField, gaugeAct]
  exact ((continuous_treeGauge z r e.1).mul (continuous_apply e)).mul
    (continuous_treeGauge z r e.tgt).inv

theorem continuous_hol_rooted (o : Pt (Torus L)) (R : ℕ) (p : Plaq (Torus L)) :
    Continuous fun U : Field (Torus L) (SU N) => hol (rootedField o R U) p := by
  have hf : ∀ e : Link (Torus L), Continuous fun U : Field (Torus L) (SU N) => rootedField o R U e :=
    fun e => ((continuous_treeGauge o R e.1).mul (continuous_apply e)).mul
      (continuous_treeGauge o R e.tgt).inv
  unfold hol
  exact (((hf _).mul (hf _)).mul (hf _).inv).mul (hf _).inv

theorem continuous_rootedPlaq (α : ℝ) (o : Pt (Torus L)) (R : ℕ) (p : Plaq (Torus L)) :
    Continuous fun U : Field (Torus L) (SU N) => rootedPlaq α o R U p := by
  show Continuous fun U : Field (Torus L) (SU N) =>
    Real.sqrt α • skewL N (hol (rootedField o R U) p : Matrix (Fin N) (Fin N) ℂ)
  exact (continuous_const (y := Real.sqrt α)).smul ((skewL N).continuous.comp
    (continuous_subtype_val.comp (continuous_hol_rooted o R p)))

end YMFlow.Lib.Graphs
