module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix

/-!
# The block sum from the spins is a contraction

Each normalized block average and the first smoothing are contractions
in the counting-measure norm, as used in lines 4836–4838.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem cubic_real_schur_sq {X Y : Type} [Fintype X] [Fintype Y]
    (A : Matrix X Y ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hrow : ∀ x, ∑ y, |A x y| ≤ α) (hcol : ∀ y, ∑ x, |A x y| ≤ β) (f : Y → ℝ) :
    ∑ x, (A *ᵥ f) x ^ 2 ≤ α * β * ∑ y, f y ^ 2 := by
  let g := A *ᵥ f
  have hh := schurTest X Y A (fun _ => 1) (fun _ => 1) α β (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun x => by simpa only [mul_one] using hrow x) (fun y => by simpa only [mul_one] using hcol y) g f
  have hg : g ⬝ᵥ (A *ᵥ f) = ∑ x, g x ^ 2 := by simp only [g, dotProduct, pow_two]
  rw [hg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  let a := Real.sqrt (∑ x, g x ^ 2)
  let d := Real.sqrt (α * β) * Real.sqrt (∑ y, f y ^ 2)
  have ha : a ^ 2 = ∑ x, g x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hd : d ^ 2 = α * β * ∑ y, f y ^ 2 := by
    dsimp [d]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hα hβ),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← ha, Real.sqrt_sq (Real.sqrt_nonneg _)] at hh
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have had : a ≤ d := by
    by_cases h : 0 < a
    · exact le_of_mul_le_mul_right (a := a) (by nlinarith only [hh]) h
    · exact (not_lt.mp h).trans hd0
  rw [← hd]
  exact ha ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) had 2

private theorem cubic_complex_schur_sq {X Y : Type} [Fintype X] [Fintype Y]
    (A : Matrix X Y ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hrow : ∀ x, ∑ y, |A x y| ≤ α) (hcol : ∀ y, ∑ x, |A x y| ≤ β) (f : Y → ℂ) :
    ∑ x, ‖(A.map Complex.ofReal *ᵥ f) x‖ ^ 2 ≤ α * β * ∑ y, ‖f y‖ ^ 2 := by
  have hre x : ((A.map Complex.ofReal *ᵥ f) x).re = (A *ᵥ fun y => (f y).re) x := by
    simp [Matrix.mulVec, dotProduct, Complex.mul_re]
  have him x : ((A.map Complex.ofReal *ᵥ f) x).im = (A *ᵥ fun y => (f y).im) x := by
    simp [Matrix.mulVec, dotProduct, Complex.mul_im]
  simp_rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Finset.sum_add_distrib, mul_add]
  simpa only [pow_two] using add_le_add
    (cubic_real_schur_sq A α β hα hβ hrow hcol (fun y => (f y).re))
    (cubic_real_schur_sq A α β hα hβ hrow hcol (fun y => (f y).im))

private theorem cubic_smoothing_form {N : ℕ} [NeZero N] (x z : TorusSite N) :
    smoothing N x z = (7 / 8 : ℝ) * (if z = x then 1 else 0) +
      (64 : ℝ)⁻¹ * ∑ k, ((if z = x + unitSite k then 1 else 0) +
        (if z = x - unitSite k then 1 else 0)) := by
  classical
  by_cases h : z = x
  · subst z
    simp only [smoothing, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, laplacian, Matrix.of_apply, ite_true]
    ring
  · simp only [smoothing, Matrix.add_apply, Matrix.one_apply_ne (Ne.symm h), Matrix.smul_apply,
      smul_eq_mul, laplacian, Matrix.of_apply, h, ite_false, sub_zero, mul_zero, zero_add]

private theorem cubic_smoothing_contraction {N : ℕ} [NeZero N] (f : TorusSite N → ℂ) :
    ∑ x, ‖((smoothing N).map Complex.ofReal *ᵥ f) x‖ ^ 2 ≤ ∑ y, ‖f y‖ ^ 2 := by
  classical
  have hn x z : 0 ≤ smoothing N x z := by
    rw [cubic_smoothing_form]
    exact add_nonneg (mul_nonneg (by norm_num) (by split_ifs <;> norm_num))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))
  have hr x : ∑ z, |smoothing N x z| ≤ 1 := by
    simp_rw [abs_of_nonneg (hn _ _), cubic_smoothing_form]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hc z : ∑ x, |smoothing N x z| ≤ 1 := by
    simp_rw [abs_of_nonneg (hn _ _), cubic_smoothing_form]
    have hp (x : TorusSite N) (k : Fin 4) : (z = x + unitSite k) = (x = z - unitSite k) :=
      propext ⟨fun h => eq_sub_of_add_eq h.symm, fun h => eq_add_of_sub_eq h.symm⟩
    have hm (x : TorusSite N) (k : Fin 4) : (z = x - unitSite k) = (x = z + unitSite k) :=
      propext ⟨fun h => eq_add_of_sub_eq h.symm, fun h => eq_sub_of_add_eq h.symm⟩
    simp_rw [hp, hm, eq_comm (a := z)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  simpa only [one_mul] using cubic_complex_schur_sq _ 1 1 zero_le_one zero_le_one hr hc f

private theorem cubic_blockAvg_contraction {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b)
    (f : TorusSite (b * N) → ℂ) :
    ∑ y, ‖(((b : ℝ) • blockAvg b N).map Complex.ofReal *ᵥ f) y‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hn x y : 0 ≤ ((b : ℝ) • blockAvg b N) y x := mul_nonneg hb'.le (blockAvg_nonneg _ _ _ _)
  have hr y : ∑ x, |((b : ℝ) • blockAvg b N) y x| ≤ (b : ℝ) ^ 2 := by
    simp_rw [abs_of_nonneg (hn _ _), Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hh := congrFun (blockAvg_const gaussianReferencePlaneWave b N hb) y
    simp only [Matrix.mulVec, dotProduct, mul_one] at hh
    rw [hh, pow_two]
  have hc x : ∑ y, |((b : ℝ) • blockAvg b N) y x| ≤ ((b : ℝ) ^ 2)⁻¹ := by
    simp_rw [abs_of_nonneg (hn _ _), Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hh := congrFun (blockAvg_transpose_const gaussianReferencePlaneWave b N hb) x
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one] at hh
    rw [hh]
    field_simp
    rfl
  have h := cubic_complex_schur_sq _ _ _ (by positivity) (by positivity) hr hc f
  rwa [mul_inv_cancel₀ (pow_ne_zero _ hb'.ne'), one_mul] at h

private theorem cubic_blockAvg_cast_contraction {b N n : ℕ} [NeZero b] [NeZero N] [NeZero n]
    (he : n = b * N) (hb : Odd b) (f : TorusSite n → ℂ) :
    ∑ y, ‖(((b : ℝ) • (Matrix.of fun y x => blockAvg b N y (castSite he x))).map
      Complex.ofReal *ᵥ f) y‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  subst n
  exact cubic_blockAvg_contraction hb f

private theorem cubic_extEll_pos (C : ObservationChain) (e : ℕ) : 0 < C.extEll e := by
  cases e with
  | zero => exact zero_lt_one
  | succ e => exact pow_pos (Nat.cast_pos.mpr C.b_pos) e

private theorem cubic_step_contraction (C : ObservationChain) (hb : Odd C.b)
    (e : ℕ) (h : e ≤ C.M) (f : TorusSite (C.extSide e) → ℂ) :
    ∑ y, ‖(((C.extEll (e + 1) / C.extEll e) • C.stepMean e h).map Complex.ofReal *ᵥ f) y‖ ^ 2
      ≤ ∑ x, ‖f x‖ ^ 2 := by
  cases e with
  | zero =>
    have hh : C.extEll (0 + 1) / C.extEll 0 = 1 := by simp [ObservationChain.extEll]
    rw [hh, one_smul]
    exact cubic_smoothing_contraction f
  | succ e =>
    have hpos : (0 : ℝ) < C.b := Nat.cast_pos.mpr C.b_pos
    have hh : C.extEll (e + 1 + 1) / C.extEll (e + 1) = C.b := by
      change ((C.b : ℝ) ^ (e + 1)) / ((C.b : ℝ) ^ e) = _
      rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hpos.ne')]
    rw [hh]
    exact cubic_blockAvg_cast_contraction (C.side_step e (Nat.lt_of_succ_le h)) hb f

private theorem cubic_blockSum_succ (C : ObservationChain) (e d : ℕ) (h : e + (d + 1) ≤ C.M + 1) :
    C.blockSum e (d + 1) h =
      ((C.extEll (e + d + 1) / C.extEll (e + d)) • C.stepMean (e + d) (by omega)) *
        C.blockSum e d (by omega) := by
  change (C.extEll (e + d + 1) / C.extEll e) •
      (C.stepMean (e + d) (by omega) * C.meanMap e d (by omega)) = _
  unfold ObservationChain.blockSum
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp [(cubic_extEll_pos C e).ne', (cubic_extEll_pos C (e + d)).ne']

private theorem cubic_blockSum_contraction (C : ObservationChain) (hb : Odd C.b) (e d : ℕ)
    (h : e + d ≤ C.M + 1) (f : TorusSite (C.extSide e) → ℂ) :
    ∑ y, ‖((C.blockSum e d h).map Complex.ofReal *ᵥ f) y‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  induction d with
  | zero =>
    have he : C.blockSum e 0 h = 1 := by
      change (C.extEll e / C.extEll e) • (1 : Matrix (TorusSite (C.extSide e)) _ ℝ) = 1
      rw [div_self (cubic_extEll_pos C e).ne', one_smul]
    rw [he, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec]
    exact le_rfl
  | succ d ih =>
    rw [cubic_blockSum_succ]
    change (∑ y, ‖(((_ * _ : Matrix _ _ ℝ).map Complex.ofRealHom) *ᵥ f) y‖ ^ 2) ≤ _
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
    exact (cubic_step_contraction C hb (e + d) (by omega) _).trans (ih (by omega))

private theorem cubic_castSite_sum {n m : ℕ} [NeZero n] [NeZero m] (h : n = m)
    (f : TorusSite n → ℝ) : ∑ x : TorusSite m, f (castSite h.symm x) = ∑ x, f x := by
  subst m
  rfl

/-- The block sum from the spins to level `j` contracts the unweighted
counting-measure `ℓ²` norm, including the first smoothing step. -/
public theorem cubic_spinBlockSum_contraction (C : ObservationChain) (hb : Odd C.b)
    (j : ℕ) (hj : j ≤ C.M) (f : TorusSite (C.side 0) → ℂ) :
    ∑ y, ‖((C.spinBlockSum j hj).map Complex.ofReal *ᵥ f) y‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  have hc := cubic_blockSum_contraction C hb 0 (j + 1) (by omega) f
  let A := C.blockSum 0 (j + 1) (by omega)
  change (∑ y : TorusSite (C.side j),
    ‖(A.map Complex.ofReal *ᵥ f) (castSite (C.extSide_spins j).symm y)‖ ^ 2) ≤ _
  exact (cubic_castSite_sum (C.extSide_spins j) (fun u => ‖(A.map Complex.ofReal *ᵥ f) u‖ ^ 2)).le.trans hc

end Phi44.Proofs
