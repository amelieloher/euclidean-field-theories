module

public import Phi44.Proofs.S7b.Adm.Kernels
import Phi44.Proofs.S7b.Adm.Calculus
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The cubic derivative along positive test fields

The Hessian excess is nonnegative along the entire line in paper line 1520.
We use its quartic upper bound and the discriminant argument of lines 1522–1524.
-/

open Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

private theorem adm_env_one_le {r : ℝ} (hr : 0 < r) (ys : Fin 4 → TorusSite N) :
    env r 1 ys ≤ convexExpMass r := by
  unfold env
  simp only [Pi.one_apply, one_mul]
  calc
    _ ≤ ∑ z, Real.exp (-r * torusDist z (ys 0)) := by
      refine Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr.le)
      exact Finset.single_le_sum (f := fun i => torusDist z (ys i))
        (fun _ _ => coercive_dist_nonneg _ _) (Finset.mem_univ 0)
    _ ≤ _ := by
      simp_rw [torusDist_comm _ (ys 0)]
      exact convex_sum_exp r hr _

private theorem adm_quartic_base {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (h : ∀ ys : Fin 4 → TorusSite N, |derivEntry 4 H 0 ys| ≤ A * env r 1 ys)
    {f : TorusField N} (hf : ∀ y, 0 ≤ f y) :
    iteratedFDeriv ℝ 4 H 0 (fun _ => f) ≤ A * convexExpMass r * (∑ y, f y) ^ 4 := by
  rw [adm_tensor_expand]
  calc
    _ ≤ ∑ ys : Fin 4 → TorusSite N, (∏ i, f (ys i)) * (A * convexExpMass r) := by
      refine Finset.sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hf _)
      exact (le_abs_self _).trans ((h ys).trans (mul_le_mul_of_nonneg_left (adm_env_one_le hr ys) hA))
    _ = _ := by
      rw [← Finset.sum_mul, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

private theorem adm_quartic_weighted {r : ℝ} (hr : 0 < r) {w f : TorusField N}
    (hw : IsWeight w) (hf : ∀ y, 0 ≤ f y) :
    ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * f y ^ 4 ≤
      convexExpMass r * (∑ y, f y) ^ 4 := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y, ∑ x, Real.exp (-r * torusDist x y) * f y ^ 4 := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (hw x).2)
    _ ≤ ∑ y, convexExpMass r * f y ^ 4 := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.sum_mul]
      simp_rw [torusDist_comm _ y]
      exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr y) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (convexExpMass_pos hr).le
      calc
        _ = ∑ y, (f y ^ 2) ^ 2 := by simp only [← pow_mul, show 2 * 2 = 4 by decide]
        _ ≤ (∑ y, f y ^ 2) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => sq_nonneg _)
        _ ≤ ((∑ y, f y) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_sq_le_sq_sum_of_nonneg fun y _ => hf y) 2
        _ = _ := by ring

/-- The diagonal cubic estimate in Step 7, with the fourth powers bounded by
the fourth power of the ℓ¹ mass of the test field. -/
public theorem adm_diagonal_cubic {r r' κ δ Λ s σ ε : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hs : 0 ≤ s) (hsr : s ≤ r / 8) (hδ : 0 ≤ δ) (hκ : admSlowConstant r * s ^ 2 ≤ κ)
    (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hε : 0 < ε)
    (hH : ContDiff ℝ ∞ H)
    (hbase : ∀ ys : Fin 4 → TorusSite N, |derivEntry 4 H 0 ys| ≤ σ ^ 2 * ε ^ 2 * env r' 1 ys)
    (hfields : ∀ x : TorusField N, ∃ w, IsWeight w ∧
      CurvatureBounds (κ * δ) δ Λ r (hessian H x - hessian H 0) w ∧
      ∀ f : TorusField N, iteratedFDeriv ℝ 4 H x (fun _ => f) - iteratedFDeriv ℝ 4 H 0 (fun _ => f) ≤
        σ * ε ^ 2 * ∑ z, ∑ y, w z * Real.exp (-r' * torusDist z y) * f y ^ 4)
    {x w f : TorusField N} (hw : IsWeight w)
    (hx : CurvatureBounds (κ * δ) δ Λ r (hessian H x - hessian H 0) w)
    (hf : AdmSlow s f) :
    |iteratedFDeriv ℝ 3 H x (fun _ => f)| ≤
      (2 * √(convexExpMass r' * Λ) * convexExpMass (r / 2)) *
        √σ * ε * (∑ y, f y) ^ 2 * √(∑ y, w y * f y ^ 2) := by
  let P (k : ℕ) (t : ℝ) := iteratedFDeriv ℝ k H (x + t • f) (fun _ => f)
  let p (t : ℝ) := P 2 t - iteratedFDeriv ℝ 2 H 0 (fun _ => f)
  let S := ∑ y, f y
  let W := ∑ y, w y * f y ^ 2
  let M := 2 * convexExpMass r' * σ * ε ^ 2 * S ^ 4
  have hpform (t : ℝ) : p t = f ⬝ᵥ ((hessian H (x + t • f) - hessian H 0) *ᵥ f) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, adm_hessian_form, adm_hessian_form]
  have hp (t : ℝ) : 0 ≤ p t := by
    obtain ⟨v, hv, hc, _⟩ := hfields (x + t • f)
    rw [hpform]
    exact adm_slow_curvature_lower hr hs hsr hδ hκ hv hf hc
  have h0 : p 0 ≤ Λ * convexExpMass (r / 2) ^ 2 * W := by
    rw [hpform, zero_smul, add_zero]
    exact adm_slow_curvature_upper hr hΛ (by linarith only [hsr, hr]) hw hf hx
  have hS : 0 < S := Finset.sum_pos (fun y _ => hf.1 y) Finset.univ_nonempty
  have hmass := convexExpMass_pos hr'
  have hmass₂ := convexExpMass_pos (show 0 < r / 2 by positivity)
  have hM : 0 < M := by dsimp [M]; positivity
  have hP (t : ℝ) : P 4 t ≤ M := by
    obtain ⟨v, hv, _, hquartic⟩ := hfields (x + t • f)
    have hpos (y : TorusSite N) := (hf.1 y).le
    have hu := (hquartic f).trans (mul_le_mul_of_nonneg_left (adm_quartic_weighted hr' hv hpos)
      (by positivity : 0 ≤ σ * ε ^ 2))
    have hb := adm_quartic_base hr' (by positivity : 0 ≤ σ ^ 2 * ε ^ 2) hbase hpos
    have hσ₂ : σ ^ 2 ≤ σ := by nlinarith only [mul_nonneg hσ.le (sub_nonneg.mpr hσ₁)]
    have hb' : iteratedFDeriv ℝ 4 H 0 (fun _ => f) ≤ σ * (ε ^ 2 * convexExpMass r' * S ^ 4) := by
      refine hb.trans ?_
      calc
        _ = σ ^ 2 * (ε ^ 2 * convexExpMass r' * S ^ 4) := by dsimp [S]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hσ₂ (by positivity)
    change _ ≤ (σ * ε ^ 2) * (convexExpMass r' * S ^ 4) at hu
    change _ ≤ 2 * convexExpMass r' * σ * ε ^ 2 * S ^ 4
    dsimp [P]
    linarith only [hu, hb']
  have hd := adm_quadratic_discriminant hM hp (fun t => (adm_line_hasDeriv hH 2 x f t).sub_const _)
    (adm_line_hasDeriv hH 3 x f) hP
  have hh := hd.trans (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * M))
  have hW : 0 ≤ W := Finset.sum_nonneg fun y _ => mul_nonneg (hw y).1 (sq_nonneg _)
  have hroot : 0 ≤ convexExpMass r' * Λ := by positivity
  have hP0 : P 3 0 = iteratedFDeriv ℝ 3 H x (fun _ => f) := by simp only [P, zero_smul, add_zero]
  rw [← hP0]
  change |P 3 0| ≤ (2 * √(convexExpMass r' * Λ) * convexExpMass (r / 2)) * √σ * ε * S ^ 2 * √W
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [sq_abs]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt hroot, Real.sq_sqrt hσ.le, Real.sq_sqrt hW, M]
      ring

end Phi44.Proofs
