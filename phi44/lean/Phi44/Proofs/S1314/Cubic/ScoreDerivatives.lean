module

public import Phi44.Proofs.S1314.Cubic.ReferenceDensity
public import Phi44.Statements.S8a.Coordinates

/-!
# Derivatives of the nonlinear score

Beyond the Hessian estimate from the expansion lemma, the differentiated
score is the derivative of the quartic term and of the remainder.
The quadratic reference and the Wick subtraction disappear from
the third and fourth derivatives in line 4812.
-/

open Matrix Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- On smooth functions, adding one entry to the tuple on the left
differentiates the preceding entry in that coordinate. -/
public theorem cubic_derivEntry_cons {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    {k : ℕ} (i : TorusSite N) (xs : Fin k → TorusSite N) :
    (fun z => derivEntry (k + 1) H z (Fin.cons i xs)) =
      sitePartial i (fun z => derivEntry k H z xs) := by
  funext z
  rw [derivEntry, (hH.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) z).iteratedFDeriv_succ_apply_left']
  have he : Fin.tail (fun a => (Pi.single ((Fin.cons i xs : Fin (k + 1) → TorusSite N) a) 1 : TorusField N)) =
      fun a => Pi.single (xs a) 1 := by
    funext a
    simp only [Fin.tail, Fin.cons_succ]
  rw [he, Fin.cons_zero]
  rfl

public theorem cubic_derivEntry_one (H : TorusField N → ℝ) (i : TorusSite N) :
    (fun z => derivEntry 1 H z (Fin.cons i Fin.elim0)) = sitePartial i H := by
  funext z
  rw [derivEntry, iteratedFDeriv_one_apply, Fin.cons_zero]
  rfl

private theorem score_partial_smooth (F : TorusField N → ℝ) (hF : ContDiff ℝ ∞ F) (i : TorusSite N) :
    ContDiff ℝ ∞ (sitePartial i F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem sitePartial_sum_scale {Y : Type} (s : Finset Y) (F : Y → TorusField N → ℝ)
    (hF : ∀ y ∈ s, Differentiable ℝ (F y)) (c : ℝ) (i : TorusSite N) (z : TorusField N) :
    sitePartial i (fun φ => c * ∑ y ∈ s, F y φ) z = c * ∑ y ∈ s, sitePartial i (F y) z := by
  have he := ((HasFDerivAt.fun_sum fun y hy => (hF y hy z).hasFDerivAt).const_mul c).fderiv
  unfold sitePartial
  rw [show fderiv ℝ (fun φ => c * ∑ y ∈ s, F y φ) z = _ from he]
  simp only [_root_.smul_apply, smul_eq_mul, _root_.sum_apply]

private theorem linear_row_delta {Y : Type} (J : Matrix Y (TorusSite N) ℝ) (x : Y) (i : TorusSite N) :
    (J *ᵥ Pi.single i 1) x = J x i := by
  simp only [Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

private theorem sitePartial_row_pow {Y : Type} (J : Matrix Y (TorusSite N) ℝ)
    (x : Y) (i : TorusSite N) (z : TorusField N) (k : ℕ) :
    sitePartial i (fun φ => (J *ᵥ φ) x ^ k) z =
      (k : ℝ) * (J *ᵥ z) x ^ (k - 1) * J x i := by
  let L : TorusField N →L[ℝ] ℝ := (ContinuousLinearMap.proj x).comp J.mulVecLin.toContinuousLinearMap
  have hd := (L.hasFDerivAt.pow k (x := z)).fderiv
  change fderiv ℝ (fun φ => L φ ^ k) z (Pi.single i 1) = _
  rw [hd]
  simp only [_root_.smul_apply, smul_eq_mul, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    nsmul_eq_mul, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, linear_row_delta]

private theorem sitePartial_const_mul {F : TorusField N → ℝ} (hF : Differentiable ℝ F)
    (a : ℝ) (i : TorusSite N) (φ : TorusField N) :
    sitePartial i (fun ψ => a * F ψ) φ = a * sitePartial i F φ := by
  unfold sitePartial
  rw [((hF φ).hasFDerivAt.const_mul a).fderiv, _root_.smul_apply, smul_eq_mul]

private theorem sitePartial_add {F G : TorusField N → ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (i : TorusSite N) (φ : TorusField N) :
    sitePartial i (fun ψ => F ψ + G ψ) φ = sitePartial i F φ + sitePartial i G φ := by
  unfold sitePartial
  change fderiv ℝ (F + G) φ (Pi.single i 1) = _
  rw [((hF φ).hasFDerivAt.add (hG φ).hasFDerivAt).fderiv, _root_.add_apply]

private theorem polynomial_row_contDiff {Y : Type} (J : Matrix Y (TorusSite N) ℝ) (x : Y) :
    ContDiff ℝ ∞ (fun φ : TorusField N => (J *ᵥ φ) x) :=
  ((ContinuousLinearMap.proj x).comp J.mulVecLin.toContinuousLinearMap).contDiff

private theorem quartic_model_partials {Y : Type} (a : ℝ) (J : Matrix Y (TorusSite N) ℝ) (x : Y)
    (i j k l : TorusSite N) :
    let F (φ : TorusField N) := (J *ᵥ φ) x ^ 4 + a * (J *ᵥ φ) x ^ 2
    (sitePartial j (sitePartial i F) =
      fun φ => (12 * J x i * J x j) * (J *ᵥ φ) x ^ 2 + (2 * a * J x i * J x j)) ∧
    (sitePartial k (sitePartial j (sitePartial i F)) =
      fun φ => (24 * J x i * J x j * J x k) * (J *ᵥ φ) x) ∧
    (sitePartial l (sitePartial k (sitePartial j (sitePartial i F))) =
      fun _ => 24 * J x i * J x j * J x k * J x l) := by
  intro F
  let L (φ : TorusField N) := (J *ᵥ φ) x
  have hL : ContDiff ℝ ∞ L := polynomial_row_contDiff J x
  have hd (n : ℕ) : Differentiable ℝ (fun φ => L φ ^ n) := (hL.pow n).differentiable (by simp)
  have he (v : TorusSite N) (n : ℕ) (φ : TorusField N) :
      sitePartial v (fun ψ => L ψ ^ n) φ = (n : ℝ) * L φ ^ (n - 1) * J x v :=
    sitePartial_row_pow J x v φ n
  have hf : sitePartial i F = fun φ => (4 * J x i) * L φ ^ 3 + (2 * a * J x i) * L φ ^ 1 := by
    funext φ
    change sitePartial i (fun ψ => L ψ ^ 4 + a * L ψ ^ 2) φ = _
    rw [sitePartial_add (hd 4) ((hd 2).const_mul a), sitePartial_const_mul (hd 2), he, he]
    norm_num
    ring
  have hg : sitePartial j (sitePartial i F) =
      fun φ => (12 * J x i * J x j) * L φ ^ 2 + (2 * a * J x i * J x j) := by
    rw [hf]
    funext φ
    rw [sitePartial_add ((hd 3).const_mul _) ((hd 1).const_mul _),
      sitePartial_const_mul (hd 3), sitePartial_const_mul (hd 1), he, he]
    norm_num
    ring
  have hh : sitePartial k (sitePartial j (sitePartial i F)) =
      fun φ => (24 * J x i * J x j * J x k) * L φ := by
    rw [hg]
    funext φ
    rw [sitePartial_add ((hd 2).const_mul _) (differentiable_const _), sitePartial_const_mul (hd 2), he]
    unfold sitePartial
    norm_num
    ring
  refine ⟨hg, hh, ?_⟩
  rw [hh]
  funext φ
  rw [sitePartial_const_mul (hL.differentiable (by simp))]
  have hl := he l 1 φ
  simp only [Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul, pow_one] at hl
  rw [hl]

/-- The order-three and order-four derivatives of the quartic
have three and four profile factors, respectively. -/
public theorem cubic_quartic_partials {b : ℕ} [NeZero b] (m : ℕ) (ν t g : ℝ) (i j k l : TorusSite N)
    (φ : TorusField N) :
    let J : Matrix (TorusSite (b ^ (m - 0) * N)) (TorusSite N) ℝ := condMean b 0 m N ν t
    let V := quarticPart b m N ν t g
    sitePartial k (sitePartial j (sitePartial i V)) φ =
      6 * ν ^ 2 * g * ∑ x, J x i * J x j * J x k * (J *ᵥ φ) x ∧
    sitePartial l (sitePartial k (sitePartial j (sitePartial i V))) φ =
      6 * ν ^ 2 * g * ∑ x, J x i * J x j * J x k * J x l := by
  intro J V
  let a x := -6 * levelZeroCov b m N ν t x x
  let F (x : TorusSite (b ^ (m - 0) * N)) (ψ : TorusField N) :=
    (J *ᵥ ψ) x ^ 4 + a x * (J *ᵥ ψ) x ^ 2
  let c := ν ^ 2 * g / 4
  have hv : V = fun ψ => c * ∑ x, F x ψ := by
    funext ψ
    unfold V quarticPart F a
    simp only [neg_mul, ← sub_eq_add_neg, J, c]
  have hf (x : TorusSite (b ^ (m - 0) * N)) : ContDiff ℝ ∞ (F x) := by
    exact ((polynomial_row_contDiff J x).pow 4).add
      (contDiff_const.mul ((polynomial_row_contDiff J x).pow 2))
  have hs₁ : sitePartial i V = fun ψ => c * ∑ x, sitePartial i (F x) ψ := by
    rw [hv]
    funext ψ
    exact sitePartial_sum_scale univ F (fun x _ => (hf x).differentiable (by simp)) c i ψ
  have hs₂ : sitePartial j (sitePartial i V) =
      fun ψ => c * ∑ x, sitePartial j (sitePartial i (F x)) ψ := by
    rw [hs₁]
    funext ψ
    exact sitePartial_sum_scale univ _ (fun x _ => (score_partial_smooth _ (hf x) i).differentiable (by simp)) c j ψ
  have hs₃ : sitePartial k (sitePartial j (sitePartial i V)) =
      fun ψ => c * ∑ x, sitePartial k (sitePartial j (sitePartial i (F x))) ψ := by
    rw [hs₂]
    funext ψ
    exact sitePartial_sum_scale univ _ (fun x _ =>
      (score_partial_smooth _ (score_partial_smooth _ (hf x) i) j).differentiable (by simp)) c k ψ
  have hs₄ : sitePartial l (sitePartial k (sitePartial j (sitePartial i V))) =
      fun ψ => c * ∑ x, sitePartial l (sitePartial k (sitePartial j (sitePartial i (F x)))) ψ := by
    rw [hs₃]
    funext ψ
    exact sitePartial_sum_scale univ _ (fun x _ =>
      (score_partial_smooth _ (score_partial_smooth _ (score_partial_smooth _ (hf x) i) j) k).differentiable
        (by simp)) c l ψ
  constructor
  · rw [hs₃]
    have h (x : TorusSite (b ^ (m - 0) * N)) := (quartic_model_partials (a x) J x i j k l).2.1
    change c * (∑ x, sitePartial k (sitePartial j (sitePartial i (F x))) φ) = _
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show sitePartial k (sitePartial j (sitePartial i (F x))) φ = _ from congrFun (h x) φ]
    dsimp [c]
    ring
  · rw [hs₄]
    have h (x : TorusSite (b ^ (m - 0) * N)) := (quartic_model_partials (a x) J x i j k l).2.2
    change c * (∑ x, sitePartial l (sitePartial k (sitePartial j (sitePartial i (F x)))) φ) = _
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show sitePartial l (sitePartial k (sitePartial j (sitePartial i (F x)))) φ = _ from congrFun (h x) φ]
    dsimp [c]
    ring

end Phi44.Proofs
