module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Normed.Group.Tannery
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.RJ1
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13
import YMFlow.Lib.Torus.XU1

/-!
# KmAll: periodicity, Loewner monotonicity, the transverse inverse from Loewner bounds, and `Π`

`shv` … `hvec_ne_of_hsq` are copied from M1 `Proofs/Km/Legendre.lean` and `Proofs/Km/Extend.lean`,
`smul_mono` … `hsq_nonneg` from M1 `Proofs/Km.lean` (not imported). New: for a Hermitian symbol with
`cK̂_0 ≤ Y ≤ CK̂_0` at `h(k) ≠ 0`, the transverse inverse vanishes on `h` and inverts `Y` on both sides
(`tinv_of_bounds`); the entries of `Π` are bounded and measurable, so `ΠGΠ` is integrable when `G` is.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

/-! ## The transverse inverse from Loewner bounds -/

/-- A symbol between `cK̂_0` and `CK̂_0` at `h(k) ≠ 0` vanishes on `h`, is Hermitian and `Y + P_h` is
invertible. -/
theorem sym_of_bounds {Y : Matrix Dir Dir ℂ} {k : Dir → ℝ} (hv : hvec k ≠ 0) {c C : ℝ} (hc : 0 < c)
    (h1 : (c : ℂ) • symbolK0 k ≤ Y) (h2 : Y ≤ (C : ℂ) • symbolK0 k) :
    Y *ᵥ hvec k = 0 ∧ star (hvec k) ᵥ* Y = 0 ∧ Y.IsHermitian ∧ IsUnit (Y + projOf (hvec k)).det := by
  have h0 : 0 ≤ (c : ℂ) • symbolK0 k :=
    smul_nonneg (Complex.zero_le_real.2 hc.le) (Lib.Torus.K0_nonneg k)
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (h0.trans h1)
  have hH : Y.IsHermitian := hY.isHermitian
  have hq0 : Lib.Torus.qf Y (hvec k) = 0 := by
    have a1 := Lib.Torus.qf_le_of_le h2 (hvec k)
    rw [Lib.Torus.qf_smul, Lib.Torus.qf_K0 hv, piK, Lib.Torus.piOf_mulVec_self] at a1
    have a2 := Lib.Torus.qf_nonneg (h0.trans h1) (hvec k)
    have : Lib.Torus.nsq (0 : Dir → ℂ) = 0 := by simp [Lib.Torus.nsq]
    rw [this] at a1
    linarith
  have hd : star (hvec k) ⬝ᵥ (Y *ᵥ hvec k) = 0 := by
    refine Complex.ext ?_ ?_
    · exact hq0
    · exact hH.im_star_dotProduct_mulVec_self _
  have hYh : Y *ᵥ hvec k = 0 := (hY.dotProduct_mulVec_zero_iff _).1 hd
  have hhY : star (hvec k) ᵥ* Y = 0 := by
    have := congrArg star hYh
    rwa [Matrix.star_mulVec, hH.eq, star_zero] at this
  refine ⟨hYh, hhY, hH, ?_⟩
  set P := projOf (hvec k)
  set Pc := piOf (hvec k)
  set s := hsq k
  have hs : 0 < s := Lib.Misc.hsq_pos_of_ne hv
  set ε : ℝ := min (c * s) 1
  have hε : 0 < ε := lt_min (mul_pos hc hs) one_pos
  have hK0 : symbolK0 k = (s : ℂ) • Pc := Lib.Torus.symbolK0_eq hv
  have e : Y + P = (Y - (c : ℂ) • symbolK0 k + ((((c * s - ε : ℝ) : ℂ) • Pc +
      ((1 - ε : ℝ) : ℂ) • P))) + (ε : ℂ) • (1 : Matrix Dir Dir ℂ) := by
    have e1 : (1 : Matrix Dir Dir ℂ) = Pc + P := by simp only [Pc, P, piOf, sub_add_cancel]
    rw [hK0, e1]
    push_cast
    simp only [smul_smul, sub_smul, smul_add, one_smul]
    abel
  have hA : (Y - (c : ℂ) • symbolK0 k + ((((c * s - ε : ℝ) : ℂ) • Pc +
      ((1 - ε : ℝ) : ℂ) • P))).PosSemidef := by
    refine (Matrix.le_iff.1 h1).add ((Lib.Misc.piOf_psd _).smul ?_ |>.add ((Lib.Misc.projOf_psd _).smul ?_))
    · exact Complex.zero_le_real.2 (by linarith [min_le_left (c * s) 1])
    · exact Complex.zero_le_real.2 (by linarith [min_le_right (c * s) 1])
  have hB : ((ε : ℂ) • (1 : Matrix Dir Dir ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.2 hε)
  have hPD : (Y + P).PosDef := by rw [e]; exact Matrix.PosDef.posSemidef_add hA hB
  exact (Matrix.isUnit_iff_isUnit_det _).1 hPD.isUnit

/-- **The transverse inverse of a symbol between `cK̂_0` and `CK̂_0`**, at `h(k) ≠ 0`. -/
theorem tinv_of_bounds {Y : Matrix Dir Dir ℂ} {k : Dir → ℝ} (hv : hvec k ≠ 0) {c C : ℝ} (hc : 0 < c)
    (h1 : (c : ℂ) • symbolK0 k ≤ Y) (h2 : Y ≤ (C : ℂ) • symbolK0 k) :
    transInvMat Y (hvec k) *ᵥ hvec k = 0 ∧ transInvMat Y (hvec k) * Y = piK k ∧
      Y * transInvMat Y (hvec k) = piK k := by
  obtain ⟨hYh, hhY, hH, hu⟩ := sym_of_bounds hv hc h1 h2
  have hXY := transInvMat_mul hv hYh hhY hu
  refine ⟨transInvMat_mulVec_self hYh hu, hXY, ?_⟩
  have := congrArg conjTranspose hXY
  rwa [conjTranspose_mul, Lib.Torus.transInvMat_herm hH, hH.eq, Lib.Misc.piOf_herm] at this

/-- `Y = ΠYΠ` for a symbol which vanishes on `h` on both sides. -/
theorem pi_sandwich {Y : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hY : Y *ᵥ h = 0) (hY' : star h ᵥ* Y = 0) :
    piOf h * Y = Y ∧ Y * piOf h = Y := by
  refine ⟨?_, Lib.Misc.Y_mul_pi hY⟩
  rw [piOf, Matrix.sub_mul, projOf_mul_eq_zero hY', Matrix.one_mul, sub_zero]

/-! ## The entries of `Π` -/

/-- If `C_Y = ΠGΠ` on the box away from `0` and the entries of `G` are integrable, so are those of
`C_Y`. -/
theorem integrable_tinv {Y : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hG : ∀ i j, IntegrableOn (fun k => G k i j) kbox)
    (hC : ∀ k ∈ kbox, k ≠ 0 → Y.transInv k = piK k * G k * piK k) (i j : Dir) :
    IntegrableOn (fun k => Y.transInv k i j) kbox := by
  have h1 : IntegrableOn (fun k => (piK k * G k * piK k) i j) kbox := by
    simp only [Matrix.mul_apply]
    refine integrable_finsetSum _ fun b _ => ?_
    have e : (fun k => (∑ a, piK k i a * G k a b) * piK k b j) =
        fun k => ∑ a, piK k i a * (G k a b * piK k b j) := by
      funext k; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    refine integrable_finsetSum _ fun a _ => ?_
    refine Integrable.bdd_mul (c := 2) ?_ (Lib.Misc.measurable_piK i a).aestronglyMeasurable
      (ae_of_all _ fun k => Lib.Misc.norm_piK_le k i a)
    have := (hG a b).mul_bdd (c := 2) (Lib.Misc.measurable_piK b j).aestronglyMeasurable
      (ae_of_all _ fun k => Lib.Misc.norm_piK_le k b j)
    exact this
  refine h1.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, Lib.Misc.ae_ne_zero_kbox] with k hk hk0
  rw [hC k hk hk0]

end YMFlow.M2.Proofs.KmAll
