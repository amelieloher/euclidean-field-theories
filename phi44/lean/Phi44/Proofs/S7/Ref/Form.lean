module

public import Phi44.Proofs.S7.Ref.RealSymbol
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Comparison of the reference precision with the massive Laplacian

Paper equation `e.refform` (line 619), obtained by the Fourier form formula
from the real symbol bounds (lines 654–658).
-/

open scoped Matrix
open Complex Matrix

namespace Phi44.Proofs

/-- The complex plane wave with the paper's phase convention. -/
@[expose] public noncomputable def formWave {N : ℕ} (j x : TorusSite N) : ℂ :=
  exp (wavePhase j x * I)

/-- Torus plane waves are characters in the site variable. -/
public theorem formWave_char {N : ℕ} [NeZero N] (j x : TorusSite N) :
    formWave j x = ZMod.stdAddChar (∑ k, j k * x k) := by
  have hc : (∑ k, j k * x k) = ((∑ k, (j k).val * (x k).val : ℕ) : ZMod N) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hc, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold formWave wavePhase
  push_cast
  ring_nf

/-- A unit translation multiplies a plane wave by its one-coordinate phase. -/
public theorem formWave_plus {N : ℕ} [NeZero N] (j x : TorusSite N) (k : Fin 4) :
    formWave j (x + unitSite k) = formWave j x * exp (torusMomentum j k * I) := by
  classical
  have hu : ∑ l, j l * unitSite k l = j k := by
    simp [unitSite, Pi.single_apply, mul_ite]
  simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, hu,
    AddChar.map_add_eq_mul]
  congr 1
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [torusMomentum]
  push_cast
  ring_nf

private theorem formWave_minus {N : ℕ} [NeZero N] (j x : TorusSite N) (k : Fin 4) :
    formWave j (x - unitSite k) = formWave j x * exp (-(torusMomentum j k * I)) := by
  have h := formWave_plus j (x - unitSite k) k
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

private theorem laplacian_cmulVec {N : ℕ} [NeZero N] (v : TorusSite N → ℂ) (x : TorusSite N) :
    ∑ y, (laplacian N x y : ℂ) * v y =
      ∑ k, (v (x + unitSite k) + v (x - unitSite k) - 2 * v x) := by
  apply Complex.ext
  · simpa only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.add_re, Complex.sub_re, Complex.mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, show (2 : ℂ).re = 2 by norm_num,
      show (2 : ℂ).im = 0 by norm_num] using
      laplacian_mulVec_apply (fun y => (v y).re) x
  · simpa only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.add_im, Complex.sub_im, Complex.mul_im,
      ofReal_re, ofReal_im, zero_mul, add_zero, show (2 : ℂ).re = 2 by norm_num,
      show (2 : ℂ).im = 0 by norm_num] using
      laplacian_mulVec_apply (fun y => (v y).im) x

/-- The Laplacian has symbol `-ω` on a torus plane wave. -/
public theorem laplacian_formWave {N : ℕ} [NeZero N] (j x : TorusSite N) :
    ∑ y, (laplacian N x y : ℂ) * formWave j y =
      -(omegaSymbol (torusMomentum j) : ℂ) * formWave j x := by
  rw [laplacian_cmulVec]
  simp only [formWave_plus, formWave_minus, omegaSymbol, ofReal_sum, ofReal_mul, ofReal_sub,
    ofReal_one, ofReal_ofNat, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have h := two_cos (torusMomentum j k)
  rw [← ofReal_cos, neg_mul] at h
  linear_combination -(formWave j x) * h

private theorem massive_formWave {N : ℕ} [NeZero N] (t : ℝ) (j x : TorusSite N) :
    ∑ y, ((-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) x y : ℂ) * formWave j y =
      ((omegaSymbol (torusMomentum j) + t : ℝ) : ℂ) * formWave j x := by
  classical
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ofReal_add,
    ofReal_neg, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    laplacian_formWave, neg_neg, Matrix.one_apply, apply_ite Complex.ofReal, ofReal_zero,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A nonzero eigenvalue is inverted by the nonsingular matrix inverse. -/
public theorem inv_formWave {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : IsUnit A.det) (v : ι → ℂ) (a : ℝ) (ha : a ≠ 0)
    (hv : ∀ i, ∑ k, (A i k : ℂ) * v k = (a : ℂ) * v i) (i : ι) :
    ∑ k, (A⁻¹ i k : ℂ) * v k = (a⁻¹ : ℝ) * v i := by
  have hMv : A.map ofRealHom *ᵥ v = (a : ℂ) • v := funext hv
  have hh := congrArg (fun w : ι → ℂ => A⁻¹.map ofRealHom *ᵥ w) hMv
  rw [mulVec_mulVec, ← Matrix.map_mul (f := ofRealHom), Matrix.nonsing_inv_mul _ hA,
    Matrix.map_one (ofRealHom : ℝ → ℂ) (map_zero ofRealHom) (map_one ofRealHom), one_mulVec, mulVec_smul] at hh
  have hx := congrFun hh i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
    ofRealHom_eq_coe] at hx
  rw [hx, ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr ha), one_mul]

private theorem compare_form {N : ℕ} [NeZero N] (hf : TorusFourier.Stmt)
    {A B : Matrix (TorusSite N) (TorusSite N) ℝ} {a b : TorusSite N → ℝ}
    (hA : ∀ j x, ∑ y, (A x y : ℂ) * formWave j y = (a j : ℂ) * formWave j x)
    (hB : ∀ j x, ∑ y, (B x y : ℂ) * formWave j y = (b j : ℂ) * formWave j x)
    (hab : ∀ j, a j ≤ b j) :
    FormLE A B := by
  intro f
  have h₁ := congrArg Complex.re (((hf N).2.2.2 A (fun j => (a j : ℂ)) hA).2 f)
  have h₂ := congrArg Complex.re (((hf N).2.2.2 B (fun j => (b j : ℂ)) hB).2 f)
  simp only [← ofReal_natCast, ← ofReal_pow, ← ofReal_inv, ← ofReal_mul, ← ofReal_sum,
    ofReal_re] at h₁ h₂
  rw [h₁, h₂]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hab j) (sq_nonneg _))
    (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) _))

private theorem smul_formWave {N : ℕ} [NeZero N]
    {A : Matrix (TorusSite N) (TorusSite N) ℝ} {a : TorusSite N → ℝ}
    (hA : ∀ j x, ∑ y, (A x y : ℂ) * formWave j y = (a j : ℂ) * formWave j x)
    (c : ℝ) (j x : TorusSite N) :
    ∑ y, ((c • A) x y : ℂ) * formWave j y = ((c * a j : ℝ) : ℂ) * formWave j x := by
  simp only [Matrix.smul_apply, smul_eq_mul, ofReal_mul, mul_assoc, ← Finset.mul_sum, hA]

/-- The two quadratic-form comparisons in Proposition 7.1, with
constants relaxed by monotonicity. -/
public theorem refPrecision_form_bounds_of_le
    (hp : GaussianReference.planeWave.Stmt) (ha : GaussianReference.alias.Stmt)
    (hf : TorusFourier.Stmt) {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b)
    (hN : Even N) (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {c C : ℝ} (hc : c ≤ 1 / 36) (hC : 3072 ≤ C) :
    FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)))
      (refCov b m N ν t)⁻¹ ∧
    FormLE (refCov b m N ν t)⁻¹
      (C • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) := by
  let W (j : TorusSite N) := omegaSymbol (torusMomentum j) + t
  let S (j : TorusSite N) := tau b m + ∑ k : Fin 4 → Fin (b ^ m),
    aliasF (b ^ m) (torusMomentum j) k ^ 2 / aliasA (b ^ m) ν t (torusMomentum j) k
  have hW (j : TorusSite N) : 0 < W j := by
    apply add_pos_of_nonneg_of_pos _ ht.1
    exact Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hS (j : TorusSite N) : (1 / 3072 : ℝ) / W j ≤ S j ∧ S j ≤ 36 / W j :=
    refCov_symbol_bounds hp hf hb hodd m hν ht j
  have hSpos (j : TorusSite N) : 0 < S j :=
    (div_pos (by norm_num) (hW j)).trans_le (hS j).1
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
    ((referenceMatricesPosDef N).2 b m ν t hνpos ht.1).2.isUnit
  have hInv (j x : TorusSite N) :
      ∑ y, ((refCov b m N ν t)⁻¹ x y : ℂ) * formWave j y =
        ((S j)⁻¹ : ℝ) * formWave j x :=
    inv_formWave _ hunit _ _ (hSpos j).ne' (ha b hb hodd N hN m ν hν t ht.1 j) x
  have hMass := massive_formWave (N := N) t
  change (∀ j x, ∑ y, ((-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) x y : ℂ)
     * formWave j y = (W j : ℂ) * formWave j x) at hMass
  constructor
  · apply compare_form hf (smul_formWave hMass _) hInv
    intro j
    refine (mul_le_mul_of_nonneg_right hc (hW j).le).trans ?_
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (hSpos j)).mpr
    have hu := (le_div_iff₀ (hW j)).mp (hS j).2
    nlinarith only [hu]
  · apply compare_form hf hInv (smul_formWave hMass _)
    intro j
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (hW j).le)
    apply (inv_le_iff_one_le_mul₀ (hSpos j)).mpr
    have hl := (div_le_iff₀ (hW j)).mp (hS j).1
    nlinarith only [hl]

/-- The two quadratic-form comparisons in Proposition 7.1, with absolute
constants `1/36` and `3072`. -/
public theorem refPrecision_form_bounds
    (hp : GaussianReference.planeWave.Stmt) (ha : GaussianReference.alias.Stmt)
    (hf : TorusFourier.Stmt) {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (hodd : Odd b)
    (hN : Even N) (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    FormLE ((1 / 36 : ℝ) • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)))
      (refCov b m N ν t)⁻¹ ∧
    FormLE (refCov b m N ν t)⁻¹
      ((3072 : ℝ) • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))) := by
  exact refPrecision_form_bounds_of_le hp ha hf hb hodd hN m hν ht le_rfl le_rfl

end Phi44.Proofs
