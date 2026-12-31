module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Torus.Torus11

/-!
# YMFlow.Lib.Torus.Torus13

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.WSymbol2`
- `YMFlow.M1.Proofs.Fluctuation.Shift`
- `YMFlow.M1.Proofs.Fluctuation.Leg3`
- `YMFlow.M1.Proofs.Km.KBounds`
- `YMFlow.M1.Proofs.Fluctuation.Part2c`
- `YMFlow.M1.Proofs.Fluctuation.MN`
- `YMFlow.M1.Proofs.Fluctuation.TorA`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow

theorem symbolK_curl_Gf (k : Dir → ℝ) (i i' : Dir) :
    curlKern.symbolK k i i' = ∑ a : Dir, ∑ b : Dir, if a < b then Gf k i i' (a, b) else 0 := by
  rw [symbolK_curl_pi, ← sum_PI (Gf k i i')]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Fin.sum_univ_four]
  simp only [sgn, dfun, yfun, Wq_eq, Gf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  push_cast
  ring

theorem symbolK_curl_eq (k : Dir → ℝ) (i i' : Dir) :
    curlKern.symbolK k i i' = symbolK0 k i i' := by
  rw [symbolK_curl_Gf]
  have h0 := ewave_ne_zero k (unit 0)
  have h1 := ewave_ne_zero k (unit 1)
  have h2 := ewave_ne_zero k (unit 2)
  have h3 := ewave_ne_zero k (unit 3)
  unfold symbolK0 hsq
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.star_apply, Complex.ofReal_sum]
  simp only [normSq_hvec', star_hvec']
  simp only [YMFlow.Lib.Misc.hvec_eq, Fin.sum_univ_four]
  fin_cases i <;> fin_cases i' <;>
    simp [Gf, Wexp, ewave_add, ewave_neg, YMFlow.Lib.OneStep.ewave_zero] <;>
    field_simp <;> ring

/-- The shift of the links by `w`. -/
def shE (w : Pt ℤ) : Link ℤ ≃ Link ℤ := Equiv.prodCongr (Equiv.addRight w) (Equiv.refl Dir)

theorem shE_apply (w : Pt ℤ) (e : Link ℤ) : shE w e = (e.1 + w, e.2) := rfl

/-- The shifted field `X(· + w)`. -/
def sh (w : Pt ℤ) (X : Field ℤ ℝ) : Field ℤ ℝ := fun e => X (e.1 + w, e.2)

theorem act_sh {K : Kern} (hK : K.TransInv) (w : Pt ℤ) (X : Field ℤ ℝ) :
    K.act (sh w X) = sh w (K.act X) := by
  funext e
  simp only [Kern.act, sh, smul_eq_mul]
  rw [← (shE (-w)).tsum_eq]
  refine tsum_congr fun f => ?_
  simp only [shE_apply, neg_add_cancel_right]
  rw [← hK w e (f.1 + -w, f.2)]
  simp only [neg_add_cancel_right]

theorem pair_sh {K : Kern} (hK : K.TransInv) (w : Pt ℤ) (X : Field ℤ ℝ) :
    K.pair (sh w X) (sh w X) = K.pair X X := by
  unfold Kern.pair l2inner
  rw [act_sh hK]
  exact (shE w).tsum_eq fun e => X e * K.act X e

theorem l2sq_sh (w : Pt ℤ) (X : Field ℤ ℝ) : l2sq (sh w X) = l2sq X :=
  (shE w).tsum_eq fun e => X e ^ 2

theorem Tb_sh (p : BlockParams) (v : Pt ℤ) (A : Field ℤ ℝ) :
    p.Tb (sh (coarseZ p.b v) A) = sh v (p.Tb A) := by
  funext f
  rw [sh, YMFlow.Lib.Resolvent.Tb_shift]
  rfl

theorem sh_sh (w w' : Pt ℤ) (X : Field ℤ ℝ) : sh w (sh w' X) = sh (w + w') X := by
  funext e; simp only [sh, add_assoc]

theorem sh_zero (X : Field ℤ ℝ) : sh 0 X = X := by
  funext e; simp [sh]

theorem sh_unit (v : Pt ℤ) (f : Link ℤ) : sh v (unitField (f.1 + v, f.2)) = unitField f := by
  funext e
  simp only [sh, unitField_apply, Prod.mk.injEq, add_left_inj]
  exact if_congr Prod.ext_iff.symm rfl rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

theorem psd_of_inv {Y X : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hH : Y.IsHermitian) (hY : Y *ᵥ h = 0)
    (hX : 0 ≤ X) (hXY : X * Y = piOf h) (x : Dir → ℂ) : 0 ≤ qf Y x := by
  have e : Y = Yᴴ * X * Y := by rw [hH.eq, mul_assoc, hXY, YMFlow.Lib.Misc.Y_mul_pi hY]
  rw [e, ← qf_congr]
  exact qf_nonneg hX _

theorem psd_of_qf {M : Matrix Dir Dir ℂ} (hH : M.IsHermitian) (hq : ∀ x, 0 ≤ qf M x) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  refine Complex.nonneg_iff.2 ⟨hq x, ?_⟩
  exact (hH.im_star_dotProduct_mulVec_self x).symm

theorem symbolK0_eq {k : Dir → ℝ} (hh : hvec k ≠ 0) : symbolK0 k = (hsq k : ℂ) • piK k := by
  have hc : (hsq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (YMFlow.Lib.Misc.hsq_pos_of_ne hh).ne'
  rw [piK, piOf, projOf, YMFlow.Lib.Misc.hsq_dot, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rfl

theorem symbolK0_herm {k : Dir → ℝ} (hv : hvec k ≠ 0) : (symbolK0 k).IsHermitian := by
  rw [symbolK0_eq hv]
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul]
  have : star (hsq k : ℂ) = (hsq k : ℂ) := Complex.conj_ofReal _
  rw [this]
  exact congrArg _ (YMFlow.Lib.Misc.piOf_herm _)

theorem qf_K0 {k : Dir → ℝ} (hh : hvec k ≠ 0) (x : Dir → ℂ) :
    qf (symbolK0 k) x = hsq k * nsq (piK k *ᵥ x) := by
  rw [symbolK0_eq hh, qf_smul, piK, qf_piOf]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem symbolK_curl (k : Dir → ℝ) : curlKern.symbolK k = symbolK0 k := by
  ext i i'; exact symbolK_curl_eq k i i'

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem nsq_single (i : Dir) : nsq (Pi.single i 1 : Dir → ℂ) = 1 := by
  simp [nsq, dotProduct, Pi.single_apply]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

theorem l2inner_sh (w : Pt ℤ) (X Y : Field ℤ ℝ) : l2inner (sh w X) (sh w Y) = l2inner X Y :=
  (shE w).tsum_eq fun e => X e * Y e

end YMFlow.Lib.Torus
