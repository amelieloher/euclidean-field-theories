module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.PNat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Order.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.M2.Statements.Heat

/-!
# Torus lattice sums with exponential decay in the periodic distance

Taken from the proofs named
in each part below, text unchanged except for the names of the declarations it uses.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

/-! From `YMFlow.M2.Proofs.PolyBridge.Count`. -/

section PolyBridgeCount

open Finset
open YMFlow YMFlow.M2

theorem posDistTo_le {R : Type} [CommRing R] [CoordAbs R] [CoordAbsLaws R] (Ys : Finset (Pt R)) (x z : Pt R) :
    posDistTo Ys z ≤ posDistTo Ys x + pdist x z := by
  unfold posDistTo
  split_ifs with h
  · obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_eq_inf' h (fun y => pdist x y)
    rw [hxy]
    refine (Finset.inf'_le _ hy).trans ?_
    have := pdist_triangle_HeatOps z x y
    rw [pdist_comm'_HeatOps z x] at this
    omega
  · simp

theorem sum_zmod_le (L : ℕ+) {c : ℝ} (hc : 0 < c) :
    ∑ t : Torus L, Real.exp (-(c * (CoordAbs.cabs t : ℝ))) ≤ YMFlow.Lib.Graphs.B1 c := by
  have hinj : Function.Injective (fun t : Torus L => ZMod.valMinAbs t) := fun a b h => by
    rw [← ZMod.coe_valMinAbs a, ← ZMod.coe_valMinAbs b]
    exact congrArg _ h
  have e : ∀ t : Torus L, Real.exp (-(c * (CoordAbs.cabs t : ℝ))) =
      (fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) (ZMod.valMinAbs t) := fun t => by
    show Real.exp (-(c * ((ZMod.valMinAbs t).natAbs : ℝ))) = _
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [e]
  calc ∑ t : Torus L, Real.exp (-(c * |((ZMod.valMinAbs t : ℤ) : ℝ)|))
      = ∑ n ∈ Finset.univ.image (fun t : Torus L => ZMod.valMinAbs t), Real.exp (-(c * |(n : ℝ)|)) :=
        (Finset.sum_image (f := fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) (fun a _ b _ h => hinj h)).symm
    _ ≤ YMFlow.Lib.Graphs.B1 c := (YMFlow.Lib.Graphs.summable_B1 hc).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

/-- The bound of the sums over the points. -/
def ptSum (c : ℝ) : ℝ := YMFlow.Lib.Graphs.B1 (c / 4) ^ 4

theorem sum_pt_le (L : ℕ+) {c : ℝ} (hc : 0 < c) (x : Pt (Torus L)) :
    ∑ z : Pt (Torus L), Real.exp (-(c * (pdist x z : ℝ))) ≤ ptSum c := by
  have h1 : ∀ z : Pt (Torus L), Real.exp (-(c * (pdist x z : ℝ))) ≤
      ∏ k, Real.exp (-(c / 4 * (CoordAbs.cabs (x k - z k) : ℝ))) := fun z => by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have hk : ∀ k, (CoordAbs.cabs (x k - z k) : ℝ) ≤ pdist x z := fun k => by
      exact_mod_cast Finset.le_sup (f := fun i => CoordAbs.cabs (x i - z i)) (Finset.mem_univ k)
    have : ∑ k : Dir, (CoordAbs.cabs (x k - z k) : ℝ) ≤ 4 * pdist x z := by
      calc ∑ k : Dir, (CoordAbs.cabs (x k - z k) : ℝ) ≤ ∑ _k : Dir, (pdist x z : ℝ) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = 4 * pdist x z := by simp
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Fintype.prod_sum (fun k t => Real.exp (-(c / 4 * (CoordAbs.cabs (x k - t) : ℝ))))]
  have h2 : ∀ k, ∑ t : Torus L, Real.exp (-(c / 4 * (CoordAbs.cabs (x k - t) : ℝ))) ≤ YMFlow.Lib.Graphs.B1 (c / 4) := fun k => by
    rw [← (Equiv.subLeft (x k)).sum_comp]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    exact sum_zmod_le L (by linarith)
  calc ∏ k : Dir, ∑ t : Torus L, Real.exp (-(c / 4 * (CoordAbs.cabs (x k - t) : ℝ)))
      ≤ ∏ _k : Dir, YMFlow.Lib.Graphs.B1 (c / 4) :=
        Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) fun k _ => h2 k
    _ = ptSum c := by simp [ptSum]

theorem sum_link_le (L : ℕ+) {c : ℝ} (hc : 0 < c) (x : Pt (Torus L)) :
    ∑ y : Link (Torus L), Real.exp (-(c * (pdist x y.1 : ℝ))) ≤ 4 * ptSum c := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  linarith [sum_pt_le L hc x]

theorem coarsePosT_injective (b : ℕ) {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) :
    Function.Injective (coarsePosT b (Lc := Lc) Lf) := by
  intro y y' hy
  funext k
  have hk := congrFun hy k
  simp only [coarsePosT] at hk
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · have := Lf.pos; rw [h, hb, MulZeroClass.zero_mul] at this; omega
    · exact hb
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hk
  have l1 : b * (y k).val < Lf := by rw [h]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hb
  have l2 : b * (y' k).val < Lf := by rw [h]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hb
  rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h1
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hb h1)

theorem sum_coarse_le (b : ℕ) {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) {c : ℝ} (hc : 0 < c) (x : Pt (Torus Lf)) :
    ∑ y : Link (Torus Lc), Real.exp (-(c * (pdist x (coarsePosT b Lf y.1) : ℝ))) ≤ 4 * ptSum c := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  have hinj := coarsePosT_injective b h
  have : ∑ y : Pt (Torus Lc), Real.exp (-(c * (pdist x (coarsePosT b Lf y) : ℝ))) ≤
      ∑ z : Pt (Torus Lf), Real.exp (-(c * (pdist x z : ℝ))) := by
    rw [← Finset.sum_image (f := fun z => Real.exp (-(c * (pdist x z : ℝ)))) (fun a _ b _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  linarith [sum_pt_le Lf hc x]

end PolyBridgeCount

end YMFlow.Lib.LatticeSym
