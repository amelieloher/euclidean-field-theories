module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic
public import YMFlow.Defs.Lattice
public import YMFlow.Lib.Critical.Critical04
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.RL2
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.PK3
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.Series.PK1
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus09
public import YMFlow.Lib.Ward.PK1
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.Paper.Defs.AppB
public import YMFlow.Paper.Defs.AppBLat

/-! # Euclidean norms on `Dir → ℝ`, the cutoff `chiR`, `mx` bounds

Copied unchanged except for the namespace and `private`. -/

@[expose] public section
noncomputable section

namespace YMFlow.Lib.Misc

section
-- from YMFlow.M3.Proofs.Compare.gs_qfrak_le (YMFlow.M3.Proofs.Compare.Gs)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent YMFlow.Lib.Series
open scoped ContDiff
variable {N : ℕ}
theorem gs_qfrak_le (x : Dir → ℝ) : |qfrak x| ≤ esq x := by
  simp only [qfrak, esq, Fin.sum_univ_four]
  rw [_root_.abs_le]; constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

end

section
-- from YMFlow.M3.Proofs.Generator.esq_ne (YMFlow.M3.Proofs.Generator.Cir)
open scoped ContDiff Topology
open YMFlow YMFlow.Lib.Misc
variable {N : ℕ}
theorem esq_ne {x : Dir → ℝ} (hx : x ≠ 0) : esq x ≠ 0 := (esq_pos hx).ne'

end

section
-- from YMFlow.M3.Proofs.Ends.chiR_supp (YMFlow.M3.Proofs.Ends.Site)
open YMFlow YMFlow.M3 YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)
variable {N : ℕ}
variable {S : Type} {dS : SiteData S} {χ : ℝ → ℝ}
theorem chiR_supp (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {y : Dir → ℝ} (h : chiR χ R y ≠ 0) : enorm4 y ≤ 2 * R := by
  by_contra hc
  push Not at hc
  refine h (hχ.2.2.2 _ ?_)
  rw [YMFlow.Lib.Misc.esq_eq_sq, le_div_iff₀ (by positivity)]
  nlinarith

end

section
-- from YMFlow.M3.Proofs.Joint.mx_le_of_abs (YMFlow.M3.Proofs.Joint.Fr)
open YMFlow YMFlow.Lib.Ward
variable {N : ℕ}
variable {S S' S'' : Type}
theorem mx_le_of_abs {M : LieEnd N} {B : ℝ} (h : ∀ α β, |M α β| ≤ B) :
    YMFlow.Lib.Taylor.mx M ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * B := by
  unfold YMFlow.Lib.Taylor.mx
  calc ∑ α, ∑ β, |M α β| ≤ ∑ _α : LieIdx N, ∑ _β : LieIdx N, B :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => h α β
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end

end YMFlow.Lib.Misc
