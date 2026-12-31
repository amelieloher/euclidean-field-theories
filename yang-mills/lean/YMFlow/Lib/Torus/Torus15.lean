module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs07
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Torus.Torus13

/-!
# YMFlow.Lib.Torus.Torus15

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Fluctuation.TorA`
- `YMFlow.M1.Proofs.Fluctuation.TorB`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow

/-- The shift by `bv` as a bijection of `ℓ²_𝒯`. -/
def shFree (b : ℕ) (v : Pt ℤ) : {A : Field ℤ ℝ // FreeL2 b A} ≃ {A : Field ℤ ℝ // FreeL2 b A} where
  toFun A := ⟨sh (coarseZ b v) A.1, YMFlow.Lib.Graphs.freeL2_sh v A.2⟩
  invFun A := ⟨sh (coarseZ b (-v)) A.1, YMFlow.Lib.Graphs.freeL2_sh (-v) A.2⟩
  left_inv A := by
    apply Subtype.ext
    simp only [sh_sh]
    have : coarseZ b (-v) + coarseZ b v = 0 := by funext i; simp [coarseZ]
    rw [this, sh_zero]
  right_inv A := by
    apply Subtype.ext
    simp only [sh_sh]
    have : coarseZ b v + coarseZ b (-v) = 0 := by funext i; simp [coarseZ]
    rw [this, sh_zero]

theorem gammaSup_sh {K : Kern} (hK : K.TransInv) (p : BlockParams) (v : Pt ℤ) (g : Field ℤ ℝ) :
    gammaSup p K (sh (coarseZ p.b v) g) = gammaSup p K g := by
  unfold gammaSup
  rw [← (shFree p.b v).iSup_comp]
  refine iSup_congr fun A => ?_
  simp only [shFree, Equiv.coe_fn_mk]
  rw [l2inner_sh, pair_sh hK, Tb_sh, l2sq_sh]

theorem gamma_shift {K : Kern} (hK : K.TransInv) (p : BlockParams) (v : Pt ℤ) (e e' : Link ℤ) :
    K.gamma p (e.1 + coarseZ p.b v, e.2) (e'.1 + coarseZ p.b v, e'.2) = K.gamma p e e' := by
  have h1 : ∀ f : Link ℤ, gammaSup p K (unitField (f.1 + coarseZ p.b v, f.2)) =
      gammaSup p K (unitField f) := fun f => by
    rw [← gammaSup_sh hK p v, sh_unit]
  have h2 : gammaSup p K (unitField (e.1 + coarseZ p.b v, e.2) +
      unitField (e'.1 + coarseZ p.b v, e'.2)) = gammaSup p K (unitField e + unitField e') := by
    rw [← gammaSup_sh hK p v]
    congr 1
    funext x
    have a1 := congrFun (sh_unit (coarseZ p.b v) e) x
    have a2 := congrFun (sh_unit (coarseZ p.b v) e') x
    simp only [sh, Pi.add_apply] at a1 a2 ⊢
    rw [a1, a2]
  simp only [Kern.gamma, YMFlow.Lib.Graphs.inTree_shift]
  rw [h1, h1, h2]

theorem jmap_shift {K : Kern} (hK : K.TransInv) (p : BlockParams) (v : Pt ℤ) (e f : Link ℤ) :
    K.jmap p (e.1 + coarseZ p.b v, e.2) (f.1 + v, f.2) = K.jmap p e f := by
  simp only [Kern.jmap]
  rw [← (shE (coarseZ p.b v)).tsum_eq]
  refine tsum_congr fun e' => ?_
  rw [shE_apply, gamma_shift hK, YMFlow.Lib.Resolvent.TbKern_shift p f e' v]

theorem liftPt_proj (L : ℕ+) (x : Pt ℤ) : liftPt (proj L x) = fun α => x α % (L : ℤ) := by
  funext α
  simp only [liftPt, proj]
  rw [ZMod.val_intCast]

theorem eq_lift_add (L : ℕ+) (x : Pt ℤ) :
    x = liftPt (proj L x) + (L : ℤ) • (fun α => x α / (L : ℤ)) := by
  funext α
  rw [liftPt_proj]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := Int.emod_add_mul_ediv (x α) L
  linarith

end YMFlow.Lib.Torus
