module

public import YMFlow.M3.Proofs.Graphs.Target
public import YMFlow.M3.Proofs.Graphs.Walk
public import YMFlow.Lib.Graphs.RAA2

/-!
# x.graphs, stage 3b: the depth in a cell and the walks of the two gauges

The depth `d(x) = Σ_i (x_i mod b)` is one more at the end of a link of the tree than at its start. The walk of the orthogonal
gauge has the weights `h(y)/(8h(x))` between internal neighbours, `h = 2 - 16^{-d}`; the walk of the tree gauge goes back
along the link of the tree, with the weight `1/2`. Both are killed at a rate which depends on the bound of `d` only.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped Classical

variable {N : ℕ}

/-! ## The depth on `ℤ⁴` and on the tori -/

theorem depZ_add {b : ℕ} (x v : Pt ℤ) (hv : ∀ i, (b : ℤ) ∣ v i) : depZ b (x + v) = depZ b x := by
  unfold depZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Int.add_emod, Int.emod_eq_zero_of_dvd (hv i), add_zero, Int.emod_emod]

theorem depZ_lift {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (x : Pt ℤ) : depZ b (liftPt (proj L x)) = depZ b x := by
  conv_rhs => rw [YMFlow.Lib.Torus.eq_lift_add L x]
  rw [depZ_add]
  intro i
  rw [Pi.smul_apply, smul_eq_mul]
  exact Dvd.dvd.mul_right (by exact_mod_cast hb) _

/-- The cells of a torus. -/
def celT {b : ℕ} (hb : 0 < b) {L : ℕ+} (hL : b ∣ (L : ℕ)) :
    Cel (Torus L) (InCoarseT b (L := L)) (inTreeT b (L := L)) (4 * b) where
  d x := depZ b (liftPt x)
  le x := depZ_le hb _
  tgt := treeT_tgt hL
  par := treeT_parent hb hL
  dep x i h := by
    rw [← YMFlow.Lib.Torus.proj_liftPt x, ← YMFlow.Lib.Misc.proj_unit, ← Lib.Misc.proj_add, depZ_lift hL, depZ_lift hL]
    exact depZ_tree hb h

/-! ## The weights -/

section Weights

variable {R : Type} [CommRing R] {coarse : Pt R → Prop} {tree : Link R → Prop} {D : ℕ} (c : Cel R coarse tree D)

end Weights

end YMFlow.M3.Proofs.Graphs
