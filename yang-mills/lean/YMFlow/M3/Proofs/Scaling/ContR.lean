module

public import Mathlib.Tactic.Module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor37

/-!
# x.scaling, helper: the continuum kernels in `t` and in `R`

`G̊`, `S̊` and (at `x ≠ 0`) `N̊` are polynomials in `t` (entries `C²`), commute with `ad_X`, and depend on `R` through
`ς = log|x| - log R` linearly: `F_R = F_1 + (log R / log 2)(F_2 - F_1)`. For `N̊ = D^{(2)}S̊` the derivative in `x` of
`S̊` is computed at `x ≠ 0` (`|x|⁻²` and `ς` are differentiable there).
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

theorem smM_zfrak (X : Lie N) : Lib.Taylor.SmM (fun t => zfrak X t) := by
  simp only [zfrak]
  exact Lib.Taylor.SmM.smul contDiff_id (Lib.Taylor.SmM.const _)

theorem commute_zfrak (X : Lie N) (t : ℝ) : Commute (zfrak X t) (adMat X) :=
  (Commute.refl _).smul_left t

theorem smM_zz (X : Lie N) : Lib.Taylor.SmM (fun t => zfrak X t * zfrak X t) := (smM_zfrak X).mul (smM_zfrak X)

theorem commute_zz (X : Lie N) (t : ℝ) : Commute (zfrak X t * zfrak X t) (adMat X) :=
  (commute_zfrak X t).mul_left (commute_zfrak X t)

/-- `|x|²/64 + 𝔮ς/48`. -/
def sig (R : ℝ) (y : Dir → ℝ) : ℝ := esq y / 64 + qfrak y * varsig R y / 48

theorem Scirc_eq (X : Lie N) (t R : ℝ) (y : Dir → ℝ) :
    Scirc X t R y = (1 / (4 * Real.pi ^ 2)) • ((esq y)⁻¹ • (1 : LieEnd N) - sig R y • (zfrak X t * zfrak X t)) :=
  rfl

theorem smM_Scirc (X : Lie N) (R : ℝ) (y : Dir → ℝ) : Lib.Taylor.SmM (fun t => Scirc X t R y) := by
  simp only [Scirc_eq]
  exact Lib.Taylor.SmM.smul contDiff_const ((Lib.Taylor.SmM.const _).sub (Lib.Taylor.SmM.smul contDiff_const (smM_zz X)))

theorem commute_Scirc (X : Lie N) (t R : ℝ) (y : Dir → ℝ) : Commute (Scirc X t R y) (adMat X) := by
  rw [Scirc_eq]
  exact (((Commute.one_left _).smul_left _).sub_left ((commute_zz X t).smul_left _)).smul_left _

theorem smM_Gcirc (X : Lie N) (R : ℝ) (i j : Dir) (y : Dir → ℝ) : Lib.Taylor.SmM (fun t => Gcirc X t R i j y) := by
  simp only [Gcirc]
  refine Lib.Taylor.SmM.add ?_ (Lib.Taylor.SmM.smul contDiff_const ((Lib.Taylor.SmM.smul contDiff_const (smM_zfrak X)).add
    (Lib.Taylor.SmM.smul contDiff_const (smM_zz X))))
  split_ifs
  · exact smM_Scirc X R y
  · exact Lib.Taylor.SmM.const 0

theorem commute_Gcirc (X : Lie N) (t R : ℝ) (i j : Dir) (y : Dir → ℝ) : Commute (Gcirc X t R i j y) (adMat X) := by
  simp only [Gcirc]
  refine Commute.add_left ?_ ((((commute_zfrak X t).smul_left _).add_left
    ((commute_zz X t).smul_left _)).smul_left _)
  split_ifs
  · exact commute_Scirc X t R y
  · exact Commute.zero_left _

theorem varsig_log {R : ℝ} (hR : 0 < R) {y : Dir → ℝ} (hy : y ≠ 0) : varsig R y = varsig 1 y - Real.log R := by
  have h1 : enorm4 y ≠ 0 := Lib.Misc.enorm4_ne_zero hy
  simp only [varsig, div_one]
  rw [Real.log_div h1 hR.ne']

theorem Gcirc_log (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) (i j : Dir) {y : Dir → ℝ} (hy : y ≠ 0) :
    Gcirc X t R i j y = Gcirc X t 1 i j y + (Real.log R / Real.log 2) • (Gcirc X t 2 i j y - Gcirc X t 1 i j y) := by
  have h2 := Lib.SUChart.log_two_pos'
  simp only [Gcirc, Scirc]
  rw [varsig_log hR hy, varsig_log two_pos hy]
  split_ifs
  · match_scalars <;> field_simp <;> ring
  · match_scalars <;> field_simp <;> ring

theorem tc_add_smul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (r : ℝ) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun t => f t + r * g t) = taylorCoeff n f + r * taylorCoeff n g := by
  rw [Lib.Taylor.taylorCoeff_add hf (contDiff_const.mul hg) hn, Lib.Taylor.taylorCoeff_const_mul]

/-- A matrix polynomial of the form `F_R = F_1 + (log R / log 2)(F_2 - F_1)` has coefficients affine in `log R`. -/
theorem affLog_tc_of_log {F : ℝ → ℝ → LieEnd N} (hS : ∀ R, Lib.Taylor.SmM (F R))
    (hF : ∀ R, 2 ≤ R → ∀ t, F R t = F 1 t + (Real.log R / Real.log 2) • (F 2 t - F 1 t)) {n : ℕ} (hn : n ≤ 2)
    (α β : LieIdx N) : Lib.SUChart.AffLog (fun R => taylorCoeff n (fun t => F R t α β)) := by
  refine ((Lib.SUChart.AffLog.log.const_mul ((taylorCoeff n (fun t => F 2 t α β) -
    taylorCoeff n (fun t => F 1 t α β)) / Real.log 2)).add (Lib.SUChart.AffLog.const (taylorCoeff n (fun t => F 1 t α β)))).congr
    fun R hR => ?_
  have e : (fun t => F R t α β) = fun t => F 1 t α β + (Real.log R / Real.log 2) * (F 2 t α β - F 1 t α β) := by
    funext t
    rw [hF R hR t]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [e, tc_add_smul (hS 1 α β) ((hS 2 α β).sub (hS 1 α β)) _ hn, Lib.Taylor.taylorCoeff_sub (hS 2 α β) (hS 1 α β) hn]
  ring

/-! ## `N̊` at `x ≠ 0` -/

/-- The line `s ↦ x + s e_i`. -/
def lineD (x : Dir → ℝ) (i : Dir) (s : ℝ) : Dir → ℝ := x + s • Pi.single i 1

theorem hasDerivAt_lineD (x : Dir → ℝ) (i : Dir) (s : ℝ) :
    HasDerivAt (lineD x i) (Pi.single i 1) s := by
  have := ((hasDerivAt_id s).smul_const (Pi.single i 1 : Dir → ℝ)).const_add x
  simp only [one_smul] at this
  exact this

theorem contDiff_esq : ContDiff ℝ 2 (esq : (Dir → ℝ) → ℝ) := by
  unfold esq
  fun_prop

theorem contDiff_qfrak : ContDiff ℝ 2 (qfrak : (Dir → ℝ) → ℝ) := by
  unfold qfrak
  fun_prop

theorem differentiableAt_esq_line (x : Dir → ℝ) (i : Dir) :
    DifferentiableAt ℝ (fun s => esq (lineD x i s)) 0 :=
  (contDiff_esq.differentiable two_ne_zero _).comp 0 (hasDerivAt_lineD x i 0).differentiableAt

theorem differentiableAt_inv_line {x : Dir → ℝ} (hx : x ≠ 0) (i : Dir) :
    DifferentiableAt ℝ (fun s => (esq (lineD x i s))⁻¹) 0 := by
  refine (differentiableAt_esq_line x i).inv ?_
  simp only [lineD, zero_smul, add_zero]
  exact (Lib.Misc.esq_pos hx).ne'

theorem differentiableAt_qfrak_line (x : Dir → ℝ) (i : Dir) :
    DifferentiableAt ℝ (fun s => qfrak (lineD x i s)) 0 :=
  (contDiff_qfrak.differentiable two_ne_zero _).comp 0 (hasDerivAt_lineD x i 0).differentiableAt

theorem differentiableAt_sig_line {x : Dir → ℝ} (hx : x ≠ 0) {R : ℝ} (hR : 0 < R) (i : Dir) :
    DifferentiableAt ℝ (fun s => sig R (lineD x i s)) 0 := by
  have h0 : lineD x i 0 = x := by simp [lineD]
  have hs : DifferentiableAt ℝ (fun s => enorm4 (lineD x i s)) 0 := by
    simp only [enorm4]
    refine (differentiableAt_esq_line x i).sqrt ?_
    rw [h0]
    exact (Lib.Misc.esq_pos hx).ne'
  have hl : DifferentiableAt ℝ (fun s => varsig R (lineD x i s)) 0 := by
    simp only [varsig]
    refine (hs.div_const R).log ?_
    rw [h0]
    exact div_ne_zero (Lib.Misc.enorm4_ne_zero hx) hR.ne'
  simp only [sig]
  exact (((differentiableAt_esq_line x i).div_const 64).add
    (((differentiableAt_qfrak_line x i).mul hl).div_const 48))

/-- `∂_i|x|⁻²`. -/
def dInv (x : Dir → ℝ) (i : Dir) : ℝ := deriv (fun s => (esq (lineD x i s))⁻¹) 0

/-- `∂_i(|x|²/64 + 𝔮ς/48)`. -/
def dSig (R : ℝ) (x : Dir → ℝ) (i : Dir) : ℝ := deriv (fun s => sig R (lineD x i s)) 0

theorem posDeriv_Scirc (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (i : Dir) :
    posDeriv (Scirc X t R) i x =
      (1 / (4 * Real.pi ^ 2)) • (dInv x i • (1 : LieEnd N) - dSig R x i • (zfrak X t * zfrak X t)) := by
  funext α β
  simp only [posDeriv, Scirc_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have h1 := (differentiableAt_inv_line hx i).hasDerivAt
  have h2 := (differentiableAt_sig_line hx hR i).hasDerivAt
  have h := (((h1.mul_const ((1 : LieEnd N) α β)).sub (h2.mul_const ((zfrak X t * zfrak X t) α β))).const_mul
    (1 / (4 * Real.pi ^ 2)))
  exact h.deriv

theorem sig_log {R : ℝ} (hR : 0 < R) (y : Dir → ℝ) : sig R y = sig 1 y - Real.log R / 48 * qfrak y := by
  by_cases hy : y = 0
  · subst hy
    simp [sig, qfrak]
  · simp only [sig]
    rw [varsig_log hR hy]
    ring

theorem dSig_log {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (i : Dir) :
    dSig R x i = dSig 1 x i - Real.log R / 48 * deriv (fun s => qfrak (lineD x i s)) 0 := by
  simp only [dSig]
  have e : (fun s => sig R (lineD x i s)) = fun s => sig 1 (lineD x i s) - Real.log R / 48 * qfrak (lineD x i s) := by
    funext s
    rw [sig_log hR]
  rw [e]
  exact ((differentiableAt_sig_line hx one_pos i).hasDerivAt.sub
    ((differentiableAt_qfrak_line x i).hasDerivAt.const_mul _)).deriv

theorem Ncirc_eq (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (i : Dir) :
    Ncirc X t R i x = -((1 / (4 * Real.pi ^ 2)) • (dInv x i • (1 : LieEnd N) - dSig R x i •
        (zfrak X t * zfrak X t))) - ((1 / 2 : ℝ) * perpV x i) • (zfrak X t *
        ((1 / (4 * Real.pi ^ 2)) • ((esq x)⁻¹ • (1 : LieEnd N) - sig R x • (zfrak X t * zfrak X t)))) := by
  simp only [Ncirc, Dop2, posDeriv_Scirc X t hR hx i, Scirc_eq]

theorem smM_Ncirc (X : Lie N) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (i : Dir) :
    Lib.Taylor.SmM (fun t => Ncirc X t R i x) := by
  simp only [Ncirc_eq X _ hR hx i]
  exact (Lib.Taylor.SmM.smul contDiff_const ((Lib.Taylor.SmM.const _).sub (Lib.Taylor.SmM.smul contDiff_const (smM_zz X)))).neg.sub
    (Lib.Taylor.SmM.smul contDiff_const ((smM_zfrak X).mul (Lib.Taylor.SmM.smul contDiff_const
      ((Lib.Taylor.SmM.const _).sub (Lib.Taylor.SmM.smul contDiff_const (smM_zz X))))))

theorem commute_Ncirc (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (i : Dir) :
    Commute (Ncirc X t R i x) (adMat X) := by
  rw [Ncirc_eq X t hR hx i]
  have hS : Commute ((esq x)⁻¹ • (1 : LieEnd N) - sig R x • (zfrak X t * zfrak X t)) (adMat X) :=
    ((Commute.one_left _).smul_left _).sub_left ((commute_zz X t).smul_left _)
  have hD : Commute (dInv x i • (1 : LieEnd N) - dSig R x i • (zfrak X t * zfrak X t)) (adMat X) :=
    ((Commute.one_left _).smul_left _).sub_left ((commute_zz X t).smul_left _)
  exact (hD.smul_left _).neg_left.sub_left (((commute_zfrak X t).mul_left (hS.smul_left _)).smul_left _)

theorem Ncirc_log (X : Lie N) (t : ℝ) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : x ≠ 0) (i : Dir) :
    Ncirc X t R i x = Ncirc X t 1 i x + (Real.log R / Real.log 2) • (Ncirc X t 2 i x - Ncirc X t 1 i x) := by
  have h2 := Lib.SUChart.log_two_pos'
  rw [Ncirc_eq X t hR hx i, Ncirc_eq X t one_pos hx i, Ncirc_eq X t two_pos hx i, dSig_log hR hx,
    dSig_log two_pos hx, sig_log hR, sig_log two_pos]
  simp only [mul_sub, mul_smul_comm, mul_one]
  match_scalars <;> field_simp <;> ring

end YMFlow.M3.Proofs.Scaling
