module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S7.Energy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Directional derivatives for admissibility renewal

Calculus along the line in paper lines 1520–1524 and coordinate expansions of
the Hessian and fourth derivative.
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

public theorem adm_tensor_expand (k : ℕ) (x : TorusField N) (v : Fin k → TorusField N) :
    iteratedFDeriv ℝ k H x v =
      ∑ ys : Fin k → TorusSite N, (∏ i, v i (ys i)) * derivEntry k H x ys := by
  let A := iteratedFDeriv ℝ k H x
  change A v = _
  conv_lhs =>
    rw [show v = (fun i => ∑ y, v i y • Pi.single y (1 : ℝ)) from
      funext fun i => pi_eq_sum_univ' (v i)]
  change A.toMultilinearMap (fun i => ∑ y, v i y • Pi.single y 1) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun ys _ => ?_
  change A (fun i => v i (ys i) • Pi.single (ys i) 1) = _
  rw [A.map_smul_univ]
  rfl

public theorem adm_hessian_form (x f : TorusField N) :
    f ⬝ᵥ (hessian H x *ᵥ f) = iteratedFDeriv ℝ 2 H x (fun _ => f) := by
  rw [adm_tensor_expand]
  let e : (Fin 2 → TorusSite N) ≃ TorusSite N × TorusSite N := piFinTwoEquiv (fun _ => TorusSite N)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fin.prod_univ_two, hessian, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : e.symm (i, j) = ![i, j] := by
    funext a
    fin_cases a <;> rfl
  rw [he]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

public theorem adm_hessian_ge_iff (hs : ContDiff ℝ ∞ H) (c : ℝ) :
    HessianGE c H ↔ ∀ x f : TorusField N, c * ∑ i, f i ^ 2 ≤ f ⬝ᵥ (hessian H x *ᵥ f) := by
  have he (x : TorusField N) (i j : TorusSite N) :
      sitePartial i (sitePartial j H) x = hessian H x i j := by
    have hd := hs.differentiable_iteratedFDeriv (m := 1) (by simp)
    change fderiv ℝ (fun y => fderiv ℝ H y (Pi.single j 1)) x (Pi.single i 1) = _
    simp only [hessian, Matrix.of_apply, derivEntry]
    rw [(hd x).iteratedFDeriv_succ_apply_left' (m := fun l => Pi.single (![i, j] l) 1)]
    simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ, iteratedFDeriv_one_apply]
  simp only [HessianGE, he, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

public theorem adm_line_hasDeriv (hs : ContDiff ℝ ∞ H) (k : ℕ) (x f : TorusField N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k H (x + s • f) (fun _ => f))
      (iteratedFDeriv ℝ (k + 1) H (x + t • f) (fun _ => f)) t := by
  have hd := (hs.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) (x + t • f)
  have hl : HasDerivAt (fun s : ℝ => x + s • f) f t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const f).const_add x
  rw [hd.iteratedFDeriv_succ_apply_left' (m := fun _ => f)]
  exact (hd.continuousMultilinear_apply_const _).hasFDerivAt.comp_hasDerivAt t hl

public theorem adm_quadratic_discriminant {p p₁ p₂ : ℝ → ℝ} {M : ℝ}
    (hM : 0 < M) (hp : ∀ t, 0 ≤ p t) (hd : ∀ t, HasDerivAt p (p₁ t) t)
    (hdd : ∀ t, HasDerivAt p₁ (p₂ t) t) (hu : ∀ t, p₂ t ≤ M) :
    p₁ 0 ^ 2 ≤ 2 * M * p 0 := by
  let q (t : ℝ) := M / 2 * t ^ 2 - p t
  have hq (t : ℝ) : HasDerivAt q (M * t - p₁ t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul (M / 2)).sub (hd t) using 1
    simp only [Nat.cast_ofNat, mul_one]
    ring
  have hq' (t : ℝ) : HasDerivAt (deriv q) (M - p₂ t) t := by
    rw [show deriv q = fun s => M * s - p₁ s from funext fun s => (hq s).deriv]
    have hh := ((hasDerivAt_id' t).const_mul M).sub (hdd t)
    rw [mul_one] at hh
    exact hh
  have hc := convexOn_univ_of_deriv2_nonneg (fun t => (hq t).differentiableAt)
    (fun t => (hq' t).differentiableAt) (fun t => by
      change 0 ≤ deriv (deriv q) t
      rw [(hq' t).deriv]
      exact sub_nonneg.mpr (hu t))
  have ht (t : ℝ) : q 0 + (M * 0 - p₁ 0) * t ≤ q t := by
    by_cases h : 0 < t
    · have h₁ := hc.deriv_le_slope (Set.mem_univ _) (Set.mem_univ _) h (hq 0).differentiableAt
      rw [(hq 0).deriv, slope_def_field, sub_zero, le_div_iff₀ h] at h₁
      linarith only [h₁]
    by_cases h' : t < 0
    · have h₁ := hc.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) h' (hq 0).differentiableAt
      rw [(hq 0).deriv, slope_def_field, div_le_iff₀ (sub_pos.mpr h')] at h₁
      linarith only [h₁]
    · have : t = 0 := le_antisymm (le_of_not_gt h) (le_of_not_gt h')
      subst t
      simp
  have h := ht (-p₁ 0 / M)
  have hn := hp (-p₁ 0 / M)
  simp only [q, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] at h
  have h' : 0 ≤ p 0 + p₁ 0 * (-p₁ 0 / M) + M / 2 * (-p₁ 0 / M) ^ 2 := by
    linarith only [h, hn]
  have he : (2 * M) * (p 0 + p₁ 0 * (-p₁ 0 / M) + M / 2 * (-p₁ 0 / M) ^ 2) =
      2 * M * p 0 - p₁ 0 ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg (by positivity) h')

end Phi44.Proofs
