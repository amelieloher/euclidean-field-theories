module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Coercive.Scalar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Weighted forms on slowly varying test fields

The exponential moments in paper line 1522 control the weighted Laplacian and
the upper curvature form uniformly in the torus size.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- An upper bound for the ratio of a positive test field at two sites. -/
@[expose] public def AdmSlow (s : ℝ) (f : TorusField N) : Prop :=
  (∀ x, 0 < f x) ∧ ∀ x y, f y ≤ Real.exp (s * torusDist x y) * f x

@[expose] public noncomputable def admSlowConstant (r : ℝ) : ℝ :=
  (2 * (4 / r) ^ 2) * convexExpMass (r / 2)

public theorem admSlowConstant_pos {r : ℝ} (hr : 0 < r) : 0 < admSlowConstant r := by
  have hm := convexExpMass_pos (show 0 < r / 2 by positivity)
  unfold admSlowConstant
  positivity

omit [NeZero N] in
private theorem adm_slow_diff {s : ℝ} (hs : 0 ≤ s) {f : TorusField N} (hf : AdmSlow s f)
    (x y : TorusSite N) :
    |f x - f y| ≤ (s * torusDist x y) * Real.exp (s * torusDist x y) * f x := by
  let z := s * torusDist x y
  have hz : 0 ≤ z := mul_nonneg hs (coercive_dist_nonneg _ _)
  have he : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz)
  have hxy := hf.2 x y
  have hyx := hf.2 y x
  rw [torusDist_comm y x] at hyx
  change f x ≤ Real.exp z * f y at hyx
  change f y ≤ Real.exp z * f x at hxy
  have hd : |f x - f y| ≤ (Real.exp z - 1) * f x := by
    rcases le_total (f x) (f y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hxy]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hm := mul_le_mul_of_nonneg_left h he
      linarith only [hyx, hm]
  refine hd.trans (mul_le_mul_of_nonneg_right ?_ (hf.1 x).le)
  have hb := coercive_exp_sub_one_abs z
  rwa [abs_of_nonneg he, abs_of_nonneg hz] at hb

private theorem adm_kernel_moment {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-r * d) * (d ^ 2 * Real.exp (2 * s * d)) ≤
      (2 * (4 / r) ^ 2) * Real.exp (-(r / 2) * d) := by
  have h := Real.pow_div_factorial_le_exp (x := r / 4 * d) (by positivity) 2
  norm_num at h
  have hp : d ^ 2 ≤ (2 * (4 / r) ^ 2) * Real.exp (r / 4 * d) := by
    calc
      _ = (2 * (4 / r) ^ 2) * ((r / 4 * d) ^ 2 / 2) := by field_simp [hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  calc
    _ ≤ Real.exp (-r * d) * (((2 * (4 / r) ^ 2) * Real.exp (r / 4 * d)) *
        Real.exp (2 * s * d)) := by gcongr
    _ = (2 * (4 / r) ^ 2) * Real.exp ((-r + r / 4 + 2 * s) * d) := by
      rw [show (-r + r / 4 + 2 * s) * d = -r * d + r / 4 * d + 2 * s * d by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      gcongr
      linarith only [hs]

public theorem adm_slow_laplacian {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r / 8)
    {w f : TorusField N} (hw : IsWeight w) (hf : AdmSlow s f) :
    -(f ⬝ᵥ (weightedLaplacian r w *ᵥ f)) ≤
      admSlowConstant r * s ^ 2 * ∑ x, w x * f x ^ 2 := by
  rw [weightedLaplacian_form, neg_neg, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ y, (w x * f x ^ 2 * s ^ 2 * (2 * (4 / r) ^ 2)) *
        Real.exp (-(r / 2) * torusDist x y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      let d := torusDist x y
      have hd : 0 ≤ d := coercive_dist_nonneg _ _
      have h := pow_le_pow_left₀ (abs_nonneg _) (adm_slow_diff hs hf x y) 2
      rw [sq_abs] at h
      calc
        _ ≤ w x * Real.exp (-r * d) * (s * d * Real.exp (s * d) * f x) ^ 2 :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (hw x).1 (Real.exp_nonneg _))
        _ = (w x * f x ^ 2 * s ^ 2) * (Real.exp (-r * d) * (d ^ 2 * Real.exp (2 * s * d))) := by
          rw [show 2 * s * d = s * d + s * d by ring, Real.exp_add]
          ring
        _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_left (adm_kernel_moment hr hsr hd)
            (show 0 ≤ w x * f x ^ 2 * s ^ 2 from mul_nonneg (mul_nonneg (hw x).1 (sq_nonneg _)) (sq_nonneg _))
          simpa only [mul_assoc] using hm
    _ ≤ (w x * f x ^ 2 * s ^ 2 * (2 * (4 / r) ^ 2)) * convexExpMass (r / 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (convex_sum_exp _ (by positivity) x)
        (by have := (hw x).1; positivity)
    _ = _ := by unfold admSlowConstant; ring

public theorem adm_slow_curvature_lower {r κ δ Λ s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hsr : s ≤ r / 8) (hδ : 0 ≤ δ) (hκ : admSlowConstant r * s ^ 2 ≤ κ)
    {w f : TorusField N} {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hw : IsWeight w) (hf : AdmSlow s f) (hD : CurvatureBounds (κ * δ) δ Λ r D w) :
    0 ≤ f ⬝ᵥ (D *ᵥ f) := by
  have hl := adm_slow_laplacian hr hs hsr hw hf
  have hsum : 0 ≤ ∑ x, w x * f x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _)
  have hk := mul_le_mul_of_nonneg_right hκ hsum
  have hc := hD.1 f
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hc
  have hdiag : f ⬝ᵥ (Matrix.diagonal w *ᵥ f) = ∑ x, w x * f x ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hdiag] at hc
  have hh : 0 ≤ κ * (∑ x, w x * f x ^ 2) + f ⬝ᵥ (weightedLaplacian r w *ᵥ f) := by linarith only [hk, hl]
  linarith only [hc, mul_nonneg hδ hh]

private theorem adm_row_field {r s : ℝ} (hr : 0 < r) (hsr : s ≤ r / 2)
    {f : TorusField N} (hf : AdmSlow s f) (x : TorusSite N) :
    ∑ y, Real.exp (-r * torusDist x y) * f y ≤ convexExpMass (r / 2) * f x := by
  calc
    _ ≤ ∑ y, Real.exp (-(r / 2) * torusDist x y) * f x := by
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ ≤ Real.exp (-r * torusDist x y) * (Real.exp (s * torusDist x y) * f x) :=
          mul_le_mul_of_nonneg_left (hf.2 x y) (Real.exp_nonneg _)
        _ = Real.exp ((-r + s) * torusDist x y) * f x := by
          rw [add_mul, Real.exp_add, mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hf.1 x).le
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (by linarith only [hsr]) (coercive_dist_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (convex_sum_exp _ (by positivity) x) (hf.1 x).le

public theorem adm_slow_curvature_upper {r γ δ Λ s : ℝ} (hr : 0 < r)
    (hΛ : 0 ≤ Λ) (hsr : s ≤ r / 2)
    {w f : TorusField N} {D : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hw : IsWeight w) (hf : AdmSlow s f) (hD : CurvatureBounds γ δ Λ r D w) :
    f ⬝ᵥ (D *ᵥ f) ≤ Λ * convexExpMass (r / 2) ^ 2 * ∑ x, w x * f x ^ 2 := by
  classical
  calc
    _ ≤ ∑ x, ∑ y, f x * (Λ * env r w ![x, y]) * f y := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rw [mul_assoc (f x)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hD.2 x y)) (hf.1 y).le) (hf.1 x).le
    _ = Λ * ∑ z, w z * (∑ x, Real.exp (-r * torusDist z x) * f x) ^ 2 := by
      simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_add, Real.exp_add, pow_two, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      rw [mul_assoc Λ]
      apply mul_le_mul_of_nonneg_left _ hΛ
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← mul_left_comm, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_nonneg _) (hf.1 y).le)
          (adm_row_field hr hsr hf z) 2) (hw z).1

end Phi44.Proofs
