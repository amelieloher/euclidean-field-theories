module

public import SigmaModel.Proofs.Bg.Polymer.Mayer.Local
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Absolute summability in MayerUrsell

The absolute convergence used for finite truncation in Paper 1, L1703–L1712 and L1739.
-/

public section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Mayer

open Polymer

variable {P B : Type*} (supp : P → Finset B) (z : P → ℂ)

/-- Absolute summability of activities bounds all disjoint selections. -/
theorem summable_norm_gasWeight (hz : Summable (fun p => ‖z p‖)) :
    Summable (fun D => ‖gasWeight supp z D‖) := by
  refine (summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _) hz).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro D
  unfold gasWeight
  split_ifs
  · simp only [norm_prod]
    exact le_rfl
  · exact (norm_zero.trans_le (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- The Kotecký–Preiss majorant bounds the absolute sum over all nonempty tuples. -/
theorem summable_norm_clusterWeight.{u, v} {Q : Type u} {S : Type v}
    (supports : Q → Finset S) (activity : Q → ℂ) {κ a : Q → ℝ}
    (tree : UrsellTree.Stmt.{0}) (joining : TreeJoining.Stmt.{u})
    (hKP : KP supports κ a) (hz : ∀ p, ‖activity p‖ ≤ κ p)
    (hs : Summable (fun p => κ p * Real.exp (a p))) :
    Summable (fun c => ‖clusterWeight supports (fun c => ∏ i, activity (c.2 i)) c‖) := by
  have h := (joining (fun p q => Disjoint (supports p) (supports q)) κ a
    (fun p q => disjoint_comm) hKP (fun _ => True) (by simpa using hs)).1.1
  have hh : ∀ c : Tuple Q, ∃ i : Fin (c.1 + 1), True := fun _ => ⟨0, trivial⟩
  simp only [hh, ite_true] at h
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_)
  rw [clusterWeight, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by unfold factorialWeight; positivity), norm_prod]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_ursell_le tree (tupleGraph supports c))
      (by unfold factorialWeight; positivity))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hz _))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by unfold factorialWeight; positivity)

end SigmaModel.Bg.Mayer
