module

public import YMFlow.Paper.Defs.S11Calc
public import YMFlow.Paper.Defs.S11Crit
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.ContinuousMap.Compact
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent08

/-!
# The holomorphic calculus of the statement for a finite matrix

For the matrix of a kernel as in `HData` the circle of `matHoloC` (through `lo/2` and `2hi`, Frobenius norms)
surrounds the spectrum, and `matHoloC log` is `logE`.
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix

namespace YMFlow.M2.Proofs.CritCoeff

section Frob

open scoped Matrix.Norms.Frobenius

variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]

theorem frobC_eq (A : Matrix m n ℂ) : frobC A = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, frobC, Real.sqrt_eq_rpow]
  norm_cast

theorem frobC_mul (A : Matrix m n ℂ) (B : Matrix n l ℂ) : frobC (A * B) ≤ frobC A * frobC B := by
  rw [frobC_eq, frobC_eq, frobC_eq]; exact Matrix.frobenius_norm_mul A B

theorem frobC_smul (z : ℂ) (A : Matrix m n ℂ) : frobC (z • A) = ‖z‖ * frobC A := by
  rw [frobC_eq, frobC_eq]; exact norm_smul z A

theorem frobC_nonneg (A : Matrix m n ℂ) : 0 ≤ frobC A := Real.sqrt_nonneg _

theorem frobC_pos {A : Matrix m n ℂ} (h : A ≠ 0) : 0 < frobC A := by
  rw [frobC_eq]; exact norm_pos_iff.2 h

end Frob

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bounds of an eigenvalue by the Frobenius norms. -/
theorem eig_bounds {M : Matrix ι ι ℂ} (hM : IsUnit M.det) {z : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (he : M *ᵥ v = z • v) :
    0 < (frobC M⁻¹)⁻¹ ∧ (frobC M⁻¹)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ frobC M := by
  set w : Matrix ι Unit ℂ := Matrix.replicateCol Unit v
  have hw : w ≠ 0 := fun h0 => hv (funext fun i => congrFun (congrFun h0 i) ())
  have hw' := frobC_pos hw
  have h1 : M * w = z • w := by
    ext i j
    exact congrFun he i
  have h2 : ‖z‖ * frobC w ≤ frobC M * frobC w := by rw [← frobC_smul, ← h1]; exact frobC_mul _ _
  have h3 : z • (M⁻¹ * w) = w := by
    rw [← Matrix.mul_smul, ← h1, Matrix.nonsing_inv_mul_cancel_left _ _ hM]
  have h4 : 1 * frobC w ≤ ‖z‖ * frobC M⁻¹ * frobC w := by
    calc 1 * frobC w = ‖z‖ * frobC (M⁻¹ * w) := by rw [← frobC_smul, h3, one_mul]
      _ ≤ ‖z‖ * (frobC M⁻¹ * frobC w) := mul_le_mul_of_nonneg_left (frobC_mul _ _) (norm_nonneg _)
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_right h4 hw'
  have h6 : 0 < frobC M⁻¹ := by
    rcases (frobC_nonneg M⁻¹).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h5; linarith
    · exact h0
  exact ⟨inv_pos.2 h6, by rw [inv_le_iff_one_le_mul₀ h6]; exact h5, le_of_mul_le_mul_right h2 hw'⟩

omit [DecidableEq ι] in
/-- An eigenvalue of a Hermitian matrix is real. -/
theorem eig_real {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {z : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (he : M *ᵥ v = z • v) :
    z.im = 0 := by
  have h1 := hM.im_star_dotProduct_mulVec_self v
  rw [he, dotProduct_smul, smul_eq_mul] at h1
  have h2 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h3 : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
  rw [h2] at h1
  have h4 : (z * ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ)).im = 0 := h1
  rw [Complex.im_mul_ofReal] at h4
  exact (mul_eq_zero.1 h4).resolve_right h3.ne'

variable {d : ι → ι → ℝ} {Sd : ℝ → ℝ} {H : ι → ι → ℝ} {M ν cH c₁ : ℝ}

/-- The complex matrix of the kernel. -/
def cMat (H : ι → ι → ℝ) : Matrix ι ι ℂ := (Matrix.of H).map (↑)

omit [Fintype ι] in
theorem zH_mat (H : ι → ι → ℝ) (z : ℂ) : (z • (1 : Matrix ι ι ℂ) - cMat H) = Matrix.of (Lib.Resolvent.zH H z) := by
  ext p q
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  unfold Lib.Resolvent.zH
  refine congrArg (· - (H p q : ℂ)) ?_
  by_cases h : p = q <;> simp [h]

/-- An inverse kernel gives an invertible matrix, and conversely. -/
theorem isUnit_of_isRes {z : ℂ} {R : ι → ι → ℂ} (h : Lib.Resolvent.IsRes H z R) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - cMat H).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine IsUnit.of_mul_eq_one (Matrix.of R) ?_
  rw [zH_mat]
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine ((tsum_fintype (L := .unconditional _) _).symm.trans (h.right p q)).trans ?_
  by_cases h : p = q <;> simp [h]

theorem isRes_of_isUnit {z : ℂ} (h : IsUnit (z • (1 : Matrix ι ι ℂ) - cMat H).det) :
    Lib.Resolvent.IsRes H z fun p q => (z • (1 : Matrix ι ι ℂ) - cMat H)⁻¹ p q := by
  refine ⟨⟨∑ p, ∑ q, ‖(z • (1 : Matrix ι ι ℂ) - cMat H)⁻¹ p q‖, by positivity, fun p => Summable.of_finite, fun p => ?_⟩,
    fun p q => ?_, fun p q => ?_⟩
  · rw [tsum_fintype]
    exact Finset.single_le_sum (f := fun p => ∑ q, ‖(z • (1 : Matrix ι ι ℂ) - cMat H)⁻¹ p q‖)
      (fun _ _ => by positivity) (Finset.mem_univ p)
  · have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv _ h) p) q
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [tsum_fintype]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h1.trans ?_)
    · rw [zH_mat]; rfl
    · by_cases h : p = q <;> simp [h]
  · have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ h) p) q
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [tsum_fintype]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h1.trans ?_)
    · rw [zH_mat]; rfl
    · by_cases h : p = q <;> simp [h]

namespace HData

theorem isRes_far (hd : Lib.Resolvent.HData d Sd H M ν cH c₁) {z : ℂ} (hz : c₁ - cH / 2 ≤ ‖z - c₁‖) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - cMat H).det :=
  isUnit_of_isRes (hd.res hz).2.2.2.2.2

theorem unit_cMat (hd : Lib.Resolvent.HData d Sd H M ν cH c₁) : IsUnit (cMat H).det := by
  have h1 := (YMFlow.M2.Proofs.CritCoeff.HData.isRes_far hd (z := 0)) (by
    rw [zero_sub, norm_neg, Complex.norm_real]; linarith [le_abs_self c₁, hd.hc, Real.norm_eq_abs c₁])
  rw [zero_smul, zero_sub, Matrix.det_neg] at h1
  exact isUnit_of_mul_isUnit_right h1

omit [Fintype ι] [DecidableEq ι] in
theorem herm (hd : Lib.Resolvent.HData d Sd H M ν cH c₁) : (cMat H).IsHermitian := by
  ext p q
  change star ((H q p : ℝ) : ℂ) = ((H p q : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, hd.symm]

/-- The radius and the centre of the contour. -/
theorem holo_radius (hd : Lib.Resolvent.HData d Sd H M ν cH c₁) (p : ι) :
    0 < holoRadius (frobC (cMat H)⁻¹)⁻¹ (frobC (cMat H)) ∧
    holoRadius (frobC (cMat H)⁻¹)⁻¹ (frobC (cMat H)) < ((frobC (cMat H)⁻¹)⁻¹ / 2 + 2 * frobC (cMat H)) / 2 := by
  have h1 : (cMat H)⁻¹ * cMat H = 1 := Matrix.nonsing_inv_mul _ (YMFlow.M2.Proofs.CritCoeff.HData.unit_cMat hd)
  set w : Matrix ι Unit ℂ := fun i _ => if i = p then 1 else 0
  have hw : w ≠ 0 := fun h0 => by have := congrFun (congrFun h0 p) (); simp [w] at this
  have hw' := frobC_pos hw
  have h2 : frobC w ≤ frobC (cMat H)⁻¹ * (frobC (cMat H) * frobC w) := by
    calc frobC w = frobC ((cMat H)⁻¹ * (cMat H * w)) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ ≤ _ := (frobC_mul _ _).trans (mul_le_mul_of_nonneg_left (frobC_mul _ _) (frobC_nonneg _))
  have h3 : 1 ≤ frobC (cMat H) * frobC (cMat H)⁻¹ := by
    refine le_of_mul_le_mul_right ?_ hw'
    linarith
  have h4 : 0 < frobC (cMat H)⁻¹ := by
    rcases (frobC_nonneg (cMat H)⁻¹).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h3; linarith
    · exact h0
  have h5 : (frobC (cMat H)⁻¹)⁻¹ ≤ frobC (cMat H) := by rw [inv_le_iff_one_le_mul₀ h4]; exact h3
  have h6 := inv_pos.2 h4
  unfold holoRadius
  constructor <;> linarith

/-- On and outside the contour `z - H` is invertible. -/
theorem holo_unit (hd : Lib.Resolvent.HData d Sd H M ν cH c₁) {z : ℂ}
    (hz : holoRadius (frobC (cMat H)⁻¹)⁻¹ (frobC (cMat H)) ≤
      ‖z - ((((frobC (cMat H)⁻¹)⁻¹ / 2 + 2 * frobC (cMat H)) / 2 : ℝ) : ℂ)‖) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - cMat H).det := by
  by_contra h0
  rw [isUnit_iff_ne_zero, not_not] at h0
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at he
  have him := eig_real (YMFlow.M2.Proofs.CritCoeff.HData.herm hd) hv he.symm
  obtain ⟨h1, h2, h3⟩ := eig_bounds (YMFlow.M2.Proofs.CritCoeff.HData.unit_cMat hd) hv he.symm
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by rw [him, Complex.ofReal_im])
  have h4 : ‖z - c₁‖ < c₁ - cH / 2 := by
    by_contra h5
    exact ((YMFlow.M2.Proofs.CritCoeff.HData.isRes_far hd) (not_lt.1 h5)).ne_zero h0
  rw [hzr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h4
  have hc := hd.hc
  have h5 : 0 < z.re := by linarith [h4.1]
  rw [hzr, Complex.norm_real, Real.norm_of_nonneg h5.le] at h2 h3
  rw [hzr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
  unfold holoRadius at hz
  refine absurd hz (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith

/-- **`matHoloC log` is the logarithm of the calculus.** -/
theorem matHoloC_log (hd : Lib.Resolvent.HData d Sd H M ν cH c₁) (p q : ι) :
    matHoloC Complex.log (Matrix.of H) p q = Lib.Resolvent.logE H cH c₁ p q := by
  obtain ⟨h1, h2⟩ := (YMFlow.M2.Proofs.CritCoeff.HData.holo_radius hd) p
  exact hd.log_circle h1 h2 (Res := fun z p q => (z • (1 : Matrix ι ι ℂ) - cMat H)⁻¹ p q)
    (fun z hz => isRes_of_isUnit ((YMFlow.M2.Proofs.CritCoeff.HData.holo_unit hd) hz)) p q

end HData

end YMFlow.M2.Proofs.CritCoeff
