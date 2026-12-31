module

public import SigmaModel.Proofs.Bg.Polymer.Mayer.Absolute
public import SigmaModel.Proofs.Bg.Polymer.Mayer.Coefficients
public import SigmaModel.Proofs.Bg.Polymer.Mayer.Truncate

/-!
# MayerUrsell

The absolute bounds and exponential identity of L1680–L1684, L1703–L1712, and L1739.
Finite label restrictions use the connected-component grouping, followed by the limit
over finite sets of labels.
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg

open Polymer Mayer Filter

/-- The absolutely convergent Mayer identity from graph grouping and the two tree bounds. -/
theorem MayerUrsell.proof_of.{u, v} (expand : UrsellGraphExpansion.Stmt.{0})
    (tree : UrsellTree.Stmt.{0}) (joining : TreeJoining.Stmt.{u}) : MayerUrsell.Stmt.{u, v} := by
  intro P B supp κ a z hne hKP hz hs gas W
  have hzsum : Summable (fun p => ‖z p‖) := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p =>
    (hz p).trans (le_mul_of_one_le_right (hKP.nonneg p) (Real.one_le_exp (hKP.cost_nonneg p))))
  have hg := summable_norm_gasWeight supp z hzsum
  have hw := summable_norm_clusterWeight supp z tree joining hKP hz hs
  refine ⟨hg, hw, ?_⟩
  have hgas := tendsto_gas_restrict supp z hg
  have hcluster := (Complex.continuous_exp.tendsto _).comp (tendsto_cluster_restrict supp z hw)
  refine tendsto_nhds_unique hgas (hcluster.congr' (Eventually.of_forall (fun S => ?_)))
  exact (tsum_eq_exp_finite (supp ∘ Subtype.val) (z ∘ Subtype.val) expand
    (fun p : S => hne p) (summable_cluster_restrict supp z S hw)).symm

end SigmaModel.Bg
