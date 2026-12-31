module

public import Phi44Eps.Defs.S16.Setting
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S9.Tangent.Exponential
import Phi44Eps.Proofs.S16.Mobility.Kernel

/-!
# Convolution operators on the torus

Paper `paper/phi44eps.tex`, line 5999 ("Convolution operators commute") and line 6017. A matrix is a convolution operator if `A(x,y) = A(x-y,0)` (`IsConv`). The matrices `K_t`, `Σ_R`, `G_R` are
convolution operators. Their weighted masses `∑ₓ e^{a|x|} A(x,0)` are submultiplicative, and the pointwise decay `e^{-a|x|}` is preserved by a convolution with a finite weighted mass.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.MobilityBounds

variable {N : ℕ} [NeZero N]

/-- `A` is a convolution operator on the torus. -/
@[expose] def IsConv (A : Matrix (TorusSite N) (TorusSite N) ℝ) : Prop := ∀ x y, A x y = A (x - y) 0

/-- The weighted mass `∑ₓ e^{a|x|} A(x,0)`. -/
@[expose] noncomputable def mass (a : ℝ) (A : Matrix (TorusSite N) (TorusSite N) ℝ) : ℝ := ∑ x, Real.exp (a * torusNorm x) * A x 0

namespace IsConv

variable {A B : Matrix (TorusSite N) (TorusSite N) ℝ}

omit [NeZero N] in
theorem translate (hA : IsConv A) (a x y : TorusSite N) : A (x + a) (y + a) = A x y := by
  rw [hA, hA x y, add_sub_add_right_eq_sub]

omit [NeZero N] in
theorem of_translate (h : ∀ a x y, A (x + a) (y + a) = A x y) : IsConv A := fun x y => by
  rw [← h (-y) x y, add_neg_cancel, sub_eq_add_neg]

theorem commute (hA : IsConv A) (hB : IsConv B) : Commute A B := SourceTangent.commute_of_translate hA.translate hB.translate

theorem mul (hA : IsConv A) (hB : IsConv B) : IsConv (A * B) := of_translate fun a x y => by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight a)]
  exact sum_congr rfl fun z _ => by rw [Equiv.coe_addRight, hA.translate, hB.translate]

omit [NeZero N] in
theorem sub (hA : IsConv A) (hB : IsConv B) : IsConv (A - B) := fun x y => by
  rw [Matrix.sub_apply, Matrix.sub_apply, hA, hB]

omit [NeZero N] in
theorem add (hA : IsConv A) (hB : IsConv B) : IsConv (A + B) := fun x y => by
  rw [Matrix.add_apply, Matrix.add_apply, hA, hB]

omit [NeZero N] in
theorem smul (c : ℝ) (hA : IsConv A) : IsConv (c • A) := fun x y => by
  rw [Matrix.smul_apply, Matrix.smul_apply, hA]

omit [NeZero N] in
theorem one : IsConv (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := fun x y => by
  simp only [Matrix.one_apply, sub_eq_zero]

omit [NeZero N] in
theorem of_kernel (k : TorusField N) : IsConv (Matrix.circulant k) := fun x y => by
  rw [Matrix.circulant_apply, Matrix.circulant_apply, sub_zero]

/-- The row sums of `|A|`. -/
theorem sum_abs_row (hA : IsConv A) (x : TorusSite N) : ∑ y, |A x y| = ∑ z, |A z 0| := by
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  exact sum_congr rfl fun y _ => by rw [hA, Equiv.subLeft_apply, sub_sub_cancel]

/-- The column sums of `|A|`. -/
theorem sum_abs_col (hA : IsConv A) (y : TorusSite N) : ∑ x, |A x y| = ∑ z, |A z 0| := by
  rw [← Equiv.sum_comp (Equiv.addRight y)]
  exact sum_congr rfl fun z _ => by rw [hA, Equiv.coe_addRight, add_sub_cancel_right]

/-- **Schur's bound** for a symmetric convolution operator. -/
theorem le_smul_one (hA : IsConv A) (hs : A.IsHermitian) {L : ℝ} (hL : ∑ z, |A z 0| ≤ L) : A ≤ L • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all L)).sub hs) fun f => ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, sub_nonneg]
  have h1 : f ⬝ᵥ (A *ᵥ f) ≤ ∑ x, ∑ y, (|A x y| * f x ^ 2 / 2 + |A x y| * f y ^ 2 / 2) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have h2 : f x * (A x y * f y) ≤ |A x y| * (|f x| * |f y|) := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_mul]
      ring
    have h3 := mul_nonneg (abs_nonneg (A x y)) (sq_nonneg (|f x| - |f y|))
    rw [sub_sq, sq_abs, sq_abs] at h3
    linarith
  have h2 : ∑ x, ∑ y, |A x y| * f y ^ 2 / 2 = ∑ y, (∑ z, |A z 0|) * f y ^ 2 / 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← hA.sum_abs_col y, sum_mul, sum_div]
  have h4 : ∑ x, ∑ y, |A x y| * f x ^ 2 / 2 = ∑ x, (∑ z, |A z 0|) * f x ^ 2 / 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← hA.sum_abs_row x, sum_mul, sum_div]
  simp only [sum_add_distrib] at h1
  rw [h2, h4, ← sum_add_distrib] at h1
  refine h1.trans ?_
  rw [dotProduct, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have := mul_le_mul_of_nonneg_right hL (sq_nonneg (f x))
  linarith

/-- The weighted mass is submultiplicative. -/
theorem mass_mul_le (hA : IsConv A) (hA0 : ∀ x, 0 ≤ A x 0) (hB0 : ∀ x, 0 ≤ B x 0) {a : ℝ} (ha : 0 ≤ a) : mass a (A * B) ≤ mass a A * mass a B := by
  have h1 (x y : TorusSite N) : Real.exp (a * torusNorm x) ≤ Real.exp (a * torusNorm (x - y)) * Real.exp (a * torusNorm y) := by
    rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
    have h := FiniteSet.torusNorm_add_le (x - y) y
    rw [sub_add_cancel] at h
    exact mul_le_mul_of_nonneg_left h ha
  calc mass a (A * B) = ∑ x, ∑ y, Real.exp (a * torusNorm x) * (A (x - y) 0 * B y 0) := by
        refine sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_apply, mul_sum]
        exact sum_congr rfl fun y _ => by rw [hA x y]
    _ ≤ ∑ x, ∑ y, Real.exp (a * torusNorm (x - y)) * A (x - y) 0 * (Real.exp (a * torusNorm y) * B y 0) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        refine (mul_le_mul_of_nonneg_right (h1 x y) (mul_nonneg (hA0 _) (hB0 y))).trans_eq ?_
        ring
    _ = ∑ y, mass a A * (Real.exp (a * torusNorm y) * B y 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul, mass, ← Equiv.sum_comp (Equiv.subRight y) fun x => Real.exp (a * torusNorm x) * A x 0]
        rfl
    _ = _ := (mul_sum _ _ _).symm

/-- The decay `e^{-a|x|}` is preserved by a convolution. -/
theorem mul_apply_le (hA : IsConv A) {D a : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hA1 : ∀ x, A x 0 ≤ D * Real.exp (-(a * torusNorm x))) (hB0 : ∀ x, 0 ≤ B x 0) (x : TorusSite N) :
    (A * B) x 0 ≤ D * Real.exp (-(a * torusNorm x)) * mass a B := by
  rw [Matrix.mul_apply, mass, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h1 : Real.exp (-(a * torusNorm (x - y))) ≤ Real.exp (-(a * torusNorm x)) * Real.exp (a * torusNorm y) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := FiniteSet.torusNorm_add_le (x - y) y
    rw [sub_add_cancel] at h
    have := mul_le_mul_of_nonneg_left h ha
    linarith
  rw [hA x y]
  calc A (x - y) 0 * B y 0 ≤ D * (Real.exp (-(a * torusNorm x)) * Real.exp (a * torusNorm y)) * B y 0 :=
        mul_le_mul_of_nonneg_right ((hA1 _).trans (mul_le_mul_of_nonneg_left h1 hD)) (hB0 y)
    _ = _ := by ring

end IsConv

/-! ### The heat kernels -/

variable (N) in
/-- The matrix of `e^{tΔ}` on the torus. -/
@[expose] noncomputable def heat (t : ℝ) : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.circulant (torusHeatKernel N t)

theorem isConv_heat (t : ℝ) : IsConv (heat N t) := .of_kernel _

theorem heat_mul (s t : ℝ) : heat N s * heat N t = heat N (s + t) := by
  ext x y
  rw [Matrix.mul_apply, heat, heat, heat, Matrix.circulant_apply, ← Kernels.torusHeatKernel_mul N s t (x - y), ← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.circulant_apply, Matrix.circulant_apply, Equiv.subLeft_apply, sub_sub_cancel, sub_right_comm]

theorem heat_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : TorusSite N) : 0 ≤ heat N t x y := Kernels.torusHeatKernel_nonneg N ht (x - y)

theorem heat_apply_zero (t : ℝ) (x : TorusSite N) : heat N t x 0 = torusHeatKernel N t x := by rw [heat, Matrix.circulant_apply, sub_zero]

theorem heat_sq (s : ℝ) : heat N (s ^ 2) = smoothMatrix N s := rfl

theorem heat_half (M : ObsModel) (s : ℝ) : heat M.N (s ^ 2 / 2) = M.smooth s := rfl

theorem posSemidef_heat {t : ℝ} (ht : 0 ≤ t) : (heat N t).PosSemidef := by
  rw [← Real.sq_sqrt ht, heat_sq]
  exact Mobility.smoothMatrix_posSemidef _

/-! ### The mobility and the covariance -/

variable (M : ObsModel)

theorem isConv_window (s : ℝ) (R : ℝ≥0∞) : IsConv (M.window s R) := fun x y => by
  simp only [ObsModel.window, torusWindowMatrix, sub_zero]

theorem isConv_mobility (R : ℝ≥0∞) : IsConv (M.mobility R) := (isConv_window M _ R).smul _

theorem isConv_cov (R : ℝ≥0∞) : IsConv (M.cov R) := .of_translate fun a x y => by
  have h1 : (torusCutLawTop M.N M.ε M.g M.lam R 0).map (fun φ x => φ (x + a)) = torusCutLawTop M.N M.ε M.g M.lam R 0 := by
    refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) M.g (-M.lam) (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) 0).trans ?_
    have e : (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)).submatrix (Equiv.addRight a) (Equiv.addRight a) =
        torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R) := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
    rw [e]
    rfl
  have hT : Measurable fun (φ : TorusField M.N) x => φ (x + a) := by fun_prop
  change fieldCov (torusCutLawTop M.N M.ε M.g M.lam R 0) (x + a) (y + a) = fieldCov (torusCutLawTop M.N M.ε M.g M.lam R 0) x y
  conv_rhs => rw [← h1]
  exact (covariance_map (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable hT.aemeasurable).symm

end Phi44Eps.Proofs.MobilityBounds
