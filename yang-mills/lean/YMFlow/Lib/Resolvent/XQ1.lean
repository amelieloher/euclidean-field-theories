module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.LatticeSym.XP1
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.PK2
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Resolvent.PK4
public import YMFlow.Lib.Resolvent.PK5
public import YMFlow.Lib.Resolvent.RS2
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Series.Series04
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Ward.RJ1
public import YMFlow.Lib.Ward.Ward10
public import YMFlow.M3.Statements.Common
public import YMFlow.M3.Statements.Joint
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Paper.Defs.AppBLat

/-! # Kernels `TKer`: symmetries of `Dker0`, cutoffs, products, inversion

Copied unchanged except for the namespace and `private`. -/

@[expose] public section
noncomputable section

namespace YMFlow.Lib.Resolvent

section
-- from YMFlow.M3.Proofs.Generator.D_col (YMFlow.M3.Proofs.Generator.Aff)
open YMFlow YMFlow.M3 YMFlow.Lib.Taylor YMFlow.Lib.SUChart
variable {N b : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}
theorem D_col (X : Lie N) : (Dker0 X).CommColourX X :=
  YMFlow.Lib.Resolvent.commColourX_adj (YMFlow.Lib.SUChart.commColourX_adj X)

end

section
-- from YMFlow.M3.Proofs.Compare.cutoff_frame (YMFlow.M3.Proofs.Compare.Cut)
open YMFlow
variable {N : ℕ} {S S' : Type}
theorem cutoff_frame (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (ψ : (Dir → ℝ) → ℝ) (F : TKer N S S')
    (t : ℝ) (s : S) (s' : S') :
    (F.cutoff dS dS' ψ).frame X dS dS' t s s' = ψ (dS.pos s - dS'.pos s') • F.frame X dS dS' t s s' := by
  rw [TKer.frame, TKer.frame, YMFlow.Lib.Resolvent.eval_cutoff, Matrix.mul_smul]

end

section
-- from YMFlow.M3.Proofs.Compare.mul_smul_right (YMFlow.M3.Proofs.Compare.Pair)
open YMFlow
variable {N : ℕ}
theorem mul_smul_right {S S' S'' : Type} (c : ℝ) (F : TKer N S S') (G : TKer N S' S'') :
    F.mul (c • G) = c • F.mul G := by
  funext n s s''
  simp only [TKer.mul, Pi.smul_apply, Matrix.mul_smul, tsum_const_smul'', Finset.smul_sum, smul_ite, smul_zero]

end

section
-- from YMFlow.M3.Proofs.Compare.sz_cm_zero (YMFlow.M3.Proofs.Compare.Size)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent YMFlow.Lib.Series
open scoped ContDiff
variable {N : ℕ}
variable {b : ℕ} {X : Lie N}
theorem sz_cm_zero {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} : (0 : TKer N S S').CommMagnetic X dS dS' := by
  intro u _ n s s' α β
  have e : (fun t => (magPhase X t ((u 0 : ℝ) * dS.pos s 1) * (0 : TKer N S S').eval t (dS.shift u s) (dS'.shift u s') *
      magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β) = fun _ => 0 := funext fun t => by
    simp [TKer.eval]
  rw [e]; exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n

end

section
-- from YMFlow.M3.Proofs.Generator.D_mag (YMFlow.M3.Proofs.Generator.Aff)
open YMFlow YMFlow.M3 YMFlow.Lib.Taylor YMFlow.Lib.SUChart
variable {N b : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}
theorem D_mag (X : Lie N) : (Dker0 X).CommMagnetic X linkSites ptSites :=
  YMFlow.Lib.Resolvent.commMagnetic_adj YMFlow.Lib.Torus.shiftPos_pt YMFlow.Lib.Torus.shiftPos_link (YMFlow.Lib.SUChart.commMagnetic_adj X)
    (YMFlow.Lib.SUChart.commColourX_adj X)

end

section
-- from YMFlow.M3.Proofs.Generator.D_inv (YMFlow.M3.Proofs.Generator.Aff)
open YMFlow YMFlow.M3 YMFlow.Lib.Taylor YMFlow.Lib.SUChart
variable {N b : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {ε : ℝ} {K : Construction N ε} {q : ℕ}
theorem D_inv (X : Lie N) : (Dker0 X).CommInversion linkSites ptSites := fun n e x => by
  show ((-1 : ℝ) * 1) • Dker0 X n (linkSites.inv e) (-x) = _
  rw [YMFlow.Lib.Ward.Dker0_inv, mul_one, neg_one_smul, neg_neg]

end

section
-- from YMFlow.M3.Proofs.Generator.mul_zero_right (YMFlow.M3.Proofs.Generator.Star)
open YMFlow YMFlow.Lib.Ward
variable {N b : ℕ}
variable {S S' S'' : Type}
/-- A product in which only the order `0` of the right factor counts. -/
theorem mul_zero_right (F : TKer N S S') (G : TKer N S' S'') (hG : ∀ n, n ≠ 0 → ∀ s s', G n s s' = 0) (n : Fin 3)
    (s : S) (s'' : S'') : F.mul G n s s'' = ∑' s', F n s s' * G 0 s' s'' := by
  have h1 : ∀ s', G 1 s' s'' = 0 := fun s' => hG 1 (by decide) _ _
  have h2 : ∀ s', G 2 s' s'' = 0 := fun s' => hG 2 (by decide) _ _
  unfold TKer.mul
  simp only [Fin.sum_univ_three, h1, h2, mul_zero, tsum_zero, ite_self, add_zero]
  fin_cases n <;> simp

end

section
-- from YMFlow.M3.Proofs.Generator.fineD_eq (YMFlow.M3.Proofs.Generator.Emb)
open YMFlow YMFlow.Lib.Ward
variable {N b : ℕ}
theorem fineD_eq (b : ℕ) (X : Lie N) : fineD b X = (Dker0 (fineX b X)).mul (intOne b) := by
  classical
  funext n e x
  rw [mul_zero_right _ _ fun n hn s s' => by rw [intOne, if_neg fun h => hn h.1],
    tsum_eq_single x fun y hy => by rw [intOne, if_neg fun h => hy h.2.1, mul_zero]]
  unfold fineD intOne
  by_cases h : InCoarseZ b x <;> simp [h]

end

section
-- from YMFlow.M3.Proofs.Joint.ci_add (YMFlow.M3.Proofs.Joint.Mem)
open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor
variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace}
theorem ci_add {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F G : TKer N S S'}
    (hF : F.CommInversion dS dS') (hG : G.CommInversion dS dS') : (F + G).CommInversion dS dS' := fun n s s' => by
  show _ • (F n _ _ + G n _ _) = F n s s' + G n s s'
  rw [smul_add, hF n s s', hG n s s']

end

section
-- from YMFlow.M3.Proofs.Joint.ci_adj (YMFlow.M3.Proofs.Joint.Mem)
open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor
variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace}
theorem ci_adj {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (hF : F.CommInversion dS dS') :
    F.adj.CommInversion dS' dS := fun n s' s => by
  show _ • (F n _ _).transpose = (F n s s').transpose
  rw [← hF n s s', Matrix.transpose_smul, mul_comm]

end

section
-- from YMFlow.M3.Proofs.Joint.ci_sub (YMFlow.M3.Proofs.Joint.Mem)
open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor
variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace}
theorem ci_sub {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F G : TKer N S S'}
    (hF : F.CommInversion dS dS') (hG : G.CommInversion dS dS') : (F - G).CommInversion dS dS' := fun n s s' => by
  show _ • (F n _ _ - G n _ _) = F n s s' - G n s s'
  rw [smul_sub, hF n s s', hG n s s']

end

end YMFlow.Lib.Resolvent
