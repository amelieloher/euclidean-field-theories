module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Torus.Torus13

/-!
# YMFlow.Lib.Misc.Misc30

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.Analytic.MatNorm`
- `YMFlow.M1.Proofs.Fluctuation.MN`
- `YMFlow.M1.Proofs.Stability.Delta`
- `YMFlow.M1.Proofs.Km.MNorm`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

theorem l1_plancherel (A : Field ℤ ℝ) (hA : Summable fun e => |A e|) :
    ∑' e, A e ^ 2 = ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, ∑ i, ‖fourierField A k i‖ ^ 2 := by
  have hsq : Summable fun e => A e ^ 2 := by
    refine Summable.of_nonneg_of_le (fun e => sq_nonneg _) (fun e => ?_)
      (hA.mul_left (∑' e, |A e|))
    calc A e ^ 2 = |A e| * |A e| := by rw [← sq_abs, sq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA.le_tsum e (fun _ _ => abs_nonneg _)) (abs_nonneg _)
  rw [YMFlow.Lib.Series.tsum_link _ hsq]
  have h1 : ∀ i, ∑' x, A (x, i) ^ 2 = ∫ k, ‖FT (aseq A hA i) k‖ ^ 2 ∂fourierMeasure := by
    intro i
    rw [← norm_sq_L2, LinearIsometryEquiv.norm_map]
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (aseq A hA i)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h]
    simp [aseq]
  simp_rw [h1]
  have hi : ∀ i, Integrable (fun k => ‖FT (aseq A hA i) k‖ ^ 2) fourierMeasure := fun i =>
    ((Lp.memLp (FT (aseq A hA i))).norm).integrable_sq
  have h2 := integral_fm (fun k => ∑ i, ‖fourierField A k i‖ ^ 2)
  rw [smul_eq_mul] at h2
  rw [← h2, ← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae ?_
  have : ∀ᵐ k ∂fourierMeasure, ∀ i ∈ (Finset.univ : Finset Dir),
      (FT (aseq A hA i) : (Dir → ℝ) → ℂ) k = fourierField A k i := by
    rw [Filter.eventually_all_finset]; exact fun i _ => FT_aseq hA i
  filter_upwards [this] with k hk
  exact Finset.sum_congr rfl fun i hi => by rw [hk i hi]

theorem l1_inversion (A : Field ℤ ℝ) (hA : Summable fun e => |A e|) (e : Link ℤ) :
    A e = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, fourierField A k e.2 * ewave k e.1).re := by
  have h := (part_inversion (aseq A hA e.2) e.1).2
  have h1 : ∫ k, FT (aseq A hA e.2) k * ewave k e.1 ∂fourierMeasure =
      ∫ k, fourierField A k e.2 * ewave k e.1 ∂fourierMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [FT_aseq hA e.2] with k hk
    rw [hk]
  rw [h1, integral_fm, Complex.real_smul] at h
  have := congrArg Complex.re h
  rw [Complex.re_ofReal_mul] at this
  simpa [aseq] using this

theorem l1stmt : _root_.YMFlow.Facts.Fourier.L1Stmt := fun A hA =>
  ⟨l1_plancherel A hA, l1_inversion A hA, fun Y hY ⟨_, hC⟩ k =>
    YMFlow.Lib.Series.l1_conv A hA Y hY (fun e => (hC e).1) k⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix WithLp

theorem norm_mulVec_le (X : Matrix Dir Dir ℂ) {h : Dir → ℂ} {c : ℝ} (hh : ∀ i, ‖h i‖ ≤ c)
    (i : Dir) : ‖(X *ᵥ h) i‖ ≤ 4 * mnorm X * c := by
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j : Dir, mnorm X * c := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (YMFlow.Lib.Misc.norm_entry_le_mnorm X i j) (hh j) (norm_nonneg _)
          (YMFlow.Lib.Torus.mnorm_nonneg _)
    _ = 4 * mnorm X * c := by rw [Finset.sum_const, card_dir]; simp; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem mnorm_mul (A B : Matrix Dir Dir ℂ) : mnorm (A * B) ≤ 4 * mnorm A * mnorm B := by
  refine mnorm_le (by have := YMFlow.Lib.Torus.mnorm_nonneg A; have := YMFlow.Lib.Torus.mnorm_nonneg B; positivity) fun i j => ?_
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖A i l * B l j‖ ≤ ∑ _l : Dir, mnorm A * mnorm B :=
        Finset.sum_le_sum fun l _ => by
          rw [norm_mul]
          exact mul_le_mul (YMFlow.Lib.Misc.norm_entry_le_mnorm A i l) (YMFlow.Lib.Misc.norm_entry_le_mnorm B l j) (norm_nonneg _) (YMFlow.Lib.Torus.mnorm_nonneg A)
    _ = 4 * mnorm A * mnorm B := by simp; ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem mnorm_mul3_le (A B C : Matrix Dir Dir ℂ) :
    mnorm (A * B * C) ≤ 16 * mnorm A * mnorm B * mnorm C := by
  have h1 := YMFlow.Lib.Misc.mnorm_mul (A * B) C
  have h2 := YMFlow.Lib.Misc.mnorm_mul A B
  have h3 := YMFlow.Lib.Torus.mnorm_nonneg C
  nlinarith [YMFlow.Lib.Torus.mnorm_nonneg A, YMFlow.Lib.Torus.mnorm_nonneg B, mul_le_mul_of_nonneg_right h2 h3]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem mnorm_add (A B : Matrix Dir Dir ℂ) : mnorm (A + B) ≤ mnorm A + mnorm B :=
  mnorm_le (by have := YMFlow.Lib.Torus.mnorm_nonneg A; have := YMFlow.Lib.Torus.mnorm_nonneg B; positivity) fun i j =>
    (norm_add_le _ _).trans (add_le_add (YMFlow.Lib.Misc.norm_entry_le_mnorm A i j) (YMFlow.Lib.Misc.norm_entry_le_mnorm B i j))

theorem mnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix Dir Dir ℂ) (g : ι → ℝ)
    (h : ∀ i ∈ s, mnorm (f i) ≤ g i) : mnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact YMFlow.Lib.Misc.mnorm_le le_rfl fun i j => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (YMFlow.Lib.Misc.mnorm_add _ _).trans (add_le_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mnorm_sub (A B : Matrix Dir Dir ℂ) : mnorm (A - B) ≤ mnorm A + mnorm B :=
  mnorm_le (by have := YMFlow.Lib.Torus.mnorm_nonneg A; have := YMFlow.Lib.Torus.mnorm_nonneg B; positivity) fun i j =>
    (norm_sub_le _ _).trans (add_le_add (YMFlow.Lib.Misc.norm_entry_le_mnorm A i j) (YMFlow.Lib.Misc.norm_entry_le_mnorm B i j))

theorem mnorm_smul_Fluctuation (a : ℂ) (A : Matrix Dir Dir ℂ) : mnorm (a • A) ≤ ‖a‖ * mnorm A :=
  mnorm_le (by have := YMFlow.Lib.Torus.mnorm_nonneg A; positivity) fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (YMFlow.Lib.Misc.norm_entry_le_mnorm A i j) (norm_nonneg _)

theorem mnorm_sum {ι : Type} (s : Finset ι) (M : ι → Matrix Dir Dir ℂ) :
    mnorm (∑ z ∈ s, M z) ≤ ∑ z ∈ s, mnorm (M z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mnorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mnorm_add _ _).trans (add_le_add le_rfl ih)

theorem mnorm_ct (A : Matrix Dir Dir ℂ) : mnorm Aᴴ ≤ mnorm A :=
  mnorm_le (YMFlow.Lib.Torus.mnorm_nonneg A) fun i j => by
    rw [conjTranspose_apply, norm_star]; exact YMFlow.Lib.Misc.norm_entry_le_mnorm A j i

theorem piOf_psd (h : Dir → ℂ) : (piOf h).PosSemidef :=
  YMFlow.Lib.Torus.psd_of_qf (by rw [IsHermitian, piOf_herm]) fun x => by rw [YMFlow.Lib.Torus.qf_piOf]; exact YMFlow.Lib.Torus.nsq_nonneg _

end YMFlow.Lib.Misc
