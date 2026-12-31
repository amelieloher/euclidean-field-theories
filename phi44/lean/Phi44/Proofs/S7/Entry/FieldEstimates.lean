module

public import Phi44.Proofs.S7.Entry.Estimates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar third, fourth and fifth derivative bounds in paper lines 944–946. -/

open scoped ContDiff

namespace Phi44.Proofs.Entry

public theorem siteDerivative_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ (p : Parameters) y, |iteratedDeriv (k + 2)
      (singleSitePotential p.mass p.g) y| ≤ C * √p.g ^ k := by
  obtain ⟨C, hC, hc⟩ := scaledCurvature_deriv_bound k
  refine ⟨C, hC, fun p y => ?_⟩
  rw [siteDerivative_eq_scaled, abs_mul, abs_of_nonneg (by positivity), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hc p _) (by positivity)

@[expose] public noncomputable def siteWeight (g y : ℝ) : ℝ := min (g * y ^ 2) 1

public theorem siteWeight_eq (p : Parameters) (y : ℝ) :
    siteWeight p.g y = min ((√p.g * y) ^ 2) 1 := by
  rw [siteWeight, mul_pow, Real.sq_sqrt p.gpos.le]

private theorem sqrt_siteWeight_eq (p : Parameters) (y : ℝ) :
    √(siteWeight p.g y) = min |√p.g * y| 1 := by
  rw [siteWeight_eq, (Real.sqrt_monotone.map_min), Real.sqrt_sq_eq_abs, Real.sqrt_one]

private theorem even_scaledCurvature (p : Parameters) (u : ℝ) :
    scaledCurvature p (-u) = scaledCurvature p u := by
  have he (v : ℝ) : scaledPotential p (-v) = scaledPotential p v := by
    simp only [scaledPotential, neg_div, sitePotential_even]
  have h := iteratedDeriv_reflect he 2 u
  rw [scaledCurvature, scaledCurvature, h]
  norm_num

private theorem abs_change_lipschitz {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} (h : ∀ x, |deriv f x| ≤ C) (x y : ℝ) :
    |f y - f x| ≤ C * |y - x| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (fun v _ => hf v) (fun v _ => by simpa only [Real.norm_eq_abs] using h v)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)

public theorem third_bound :
    ∃ C ≥ 0, ∀ (p : Parameters) y,
      |iteratedDeriv 3 (singleSitePotential p.mass p.g) y| ≤ C * √p.g * √(siteWeight p.g y) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := scaledCurvature_deriv_bound 1
  obtain ⟨C₂, hC₂, hb₂⟩ := scaledCurvature_deriv_bound 2
  let C := C₁ + C₂
  refine ⟨C, add_nonneg hC₁ hC₂, fun p y => ?_⟩
  let f := iteratedDeriv 1 (scaledCurvature p)
  have hf := (scaledCurvature_contDiff p).differentiable_iteratedDeriv 1 (by simp)
  have hzero : f 0 = 0 := by
    have hh := iteratedDeriv_reflect (even_scaledCurvature p) 1 0
    simp only [pow_one, neg_zero, neg_one_mul] at hh
    change iteratedDeriv 1 (scaledCurvature p) 0 = 0
    linarith only [hh]
  have hsmall (u : ℝ) : |f u| ≤ C * min |u| 1 := by
    have hl := abs_change_lipschitz hf (fun z => by
      rw [← iteratedDeriv_succ]; exact hb₂ p z) 0 u
    change |f u - f 0| ≤ C₂ * |u - 0| at hl
    rw [hzero, sub_zero, sub_zero] at hl
    rw [mul_min_of_nonneg _ _ (add_nonneg hC₁ hC₂), mul_one]
    exact le_min (hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (abs_nonneg _)))
      ((hb₁ p u).trans (le_add_of_nonneg_right hC₂))
  rw [show (3 : ℕ) = 1 + 2 by rfl, siteDerivative_eq_scaled, pow_one, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), sqrt_siteWeight_eq, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsmall _) (Real.sqrt_nonneg _)

public theorem fourth_change_bound :
    ∃ C ≥ 0, ∀ (p : Parameters) y,
      |iteratedDeriv 4 (singleSitePotential p.mass p.g) y -
        iteratedDeriv 4 (singleSitePotential p.mass p.g) 0| ≤ C * p.g * siteWeight p.g y := by
  obtain ⟨C₂, hC₂, hb₂⟩ := scaledCurvature_deriv_bound 2
  obtain ⟨C₄, hC₄, hb₄⟩ := scaledCurvature_deriv_bound 4
  let C := 2 * C₂ + C₄
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun p y => ?_⟩
  let f := iteratedDeriv 2 (scaledCurvature p)
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv _ (scaledCurvature_contDiff p)
  have he (x : ℝ) : f (-x) = f x := by
    simpa only [f, neg_sq, one_pow, one_mul] using
      (iteratedDeriv_reflect (even_scaledCurvature p) 2 x).symm
  have hz : deriv f 0 = 0 := by
    have hh := iteratedDeriv_reflect he 1 0
    simp only [iteratedDeriv_one, neg_zero, pow_one, neg_one_mul] at hh
    linarith only [hh]
  have hf₂ (x : ℝ) : |iteratedDeriv 2 f x| ≤ C₄ := by
    unfold f
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact hb₄ p x
  have hsmall (u : ℝ) : |f u - f 0| ≤ C * min (u ^ 2) 1 := by
    rw [mul_min_of_nonneg _ _ hC, mul_one]
    refine le_min ((abs_change_at_critical hf hz hC₄ hf₂ u).trans ?_)
      ((abs_sub ..).trans ?_)
    · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hC₂]) (sq_nonneg _)
    · have h₀ := hb₂ p 0
      have hu := hb₂ p u
      change |f 0| ≤ C₂ at h₀
      change |f u| ≤ C₂ at hu
      dsimp [C]
      linarith only [h₀, hu, hC₄]
  rw [show (4 : ℕ) = 2 + 2 by rfl, siteDerivative_eq_scaled, siteDerivative_eq_scaled,
    Real.sq_sqrt p.gpos.le, mul_zero, ← mul_sub, abs_mul, abs_of_pos p.gpos,
    siteWeight_eq, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsmall _) p.gpos.le

private theorem symmetric_change {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |iteratedDeriv 2 f x| ≤ C) (x z : ℝ) :
    |(f (z + x) + f (z - x)) / 2 - f z| ≤ C * x ^ 2 := by
  let F (u : ℝ) := f (u + z) - deriv f z * u
  have hF : ContDiff ℝ ∞ F :=
    (hf.comp (contDiff_id.add contDiff_const)).sub (contDiff_const.mul contDiff_id)
  have hF₀ : deriv F 0 = 0 := by
    have hd : HasDerivAt f (deriv f z) (id 0 + z) := by
      simpa only [id_eq, zero_add] using (hf.differentiable (by simp) z).hasDerivAt
    have h := ((hd.comp 0 ((hasDerivAt_id 0).add_const z)).sub
      ((hasDerivAt_id 0).const_mul (deriv f z))).deriv
    have he : F = (f ∘ fun x => x + z) - fun y => deriv f z * y := rfl
    rw [he]
    simpa only [id_eq, mul_one, sub_self] using h
  have hF₂ (u : ℝ) : |iteratedDeriv 2 F u| ≤ C := by
    unfold F
    have hc : ContDiff ℝ 2 (fun t => f (t + z)) :=
      (hf.of_le (by simp)).comp (contDiff_id.add contDiff_const)
    have hlin : ContDiff ℝ 2 (fun t => deriv f z * t) := contDiff_const.mul contDiff_id
    rw [iteratedDeriv_fun_sub hc.contDiffAt hlin.contDiffAt,
      iteratedDeriv_comp_add_const, iteratedDeriv_const_mul_field]
    change |iteratedDeriv 2 f (u + z) - deriv f z * iteratedDeriv 2 id u| ≤ C
    simpa only [iteratedDeriv_id, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ite_false, mul_zero, sub_zero] using hb (u + z)
  have h₁ := abs_change_at_critical hF hF₀ hC hF₂ x
  have h₂ := abs_change_at_critical hF hF₀ hC hF₂ (-x)
  have h : (f (z + x) + f (z - x)) / 2 - f z =
      ((F x - F 0) + (F (-x) - F 0)) / 2 := by
    simp only [F, add_comm x z, zero_add, mul_zero, sub_zero, neg_add_eq_sub]
    ring
  rw [h, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hh := (abs_add_le ..).trans (add_le_add h₁ h₂)
  rw [neg_sq] at hh
  exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [hh])

public theorem fifth_increment_bounds :
    ∃ C ≥ 0, ∀ (p : Parameters) y z,
      let d := iteratedDeriv 5 (singleSitePotential p.mass p.g)
      |(d (z + y) - d (z - y)) / 2| ≤ C * √p.g ^ 3 * √(siteWeight p.g y) ∧
        |(d (z + y) + d (z - y)) / 2 - d z| ≤ C * √p.g ^ 3 * siteWeight p.g y := by
  obtain ⟨C₃, hC₃, hb₃⟩ := scaledCurvature_deriv_bound 3
  obtain ⟨C₄, hC₄, hb₄⟩ := scaledCurvature_deriv_bound 4
  obtain ⟨C₅, hC₅, hb₅⟩ := scaledCurvature_deriv_bound 5
  let C := 2 * C₃ + C₄ + C₅
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p y z d
  let f := iteratedDeriv 3 (scaledCurvature p)
  let r := √p.g
  let W := r * y
  let Z := r * z
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv _ (scaledCurvature_contDiff p)
  have h₄ (x : ℝ) : |deriv f x| ≤ C₄ := by
    unfold f
    rw [← iteratedDeriv_succ]
    exact hb₄ p x
  have h₅ (x : ℝ) : |iteratedDeriv 2 f x| ≤ C₅ := by
    unfold f
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact hb₅ p x
  have h₃ (x : ℝ) : |f x| ≤ C₃ := hb₃ p x
  have hL := abs_change_lipschitz (hf.differentiable (by simp)) h₄ (Z - W) (Z + W)
  have hEq : (Z + W) - (Z - W) = 2 * W := by ring
  rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hL
  have hOdd : |(f (Z + W) - f (Z - W)) / 2| ≤ C * min |W| 1 := by
    rw [mul_min_of_nonneg _ _ hC, mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min ((div_le_iff₀ (by norm_num)).mpr ?_) ((div_le_iff₀ (by norm_num)).mpr ?_)
    · have hh := mul_le_mul_of_nonneg_right (show C₄ ≤ C by dsimp [C]; linarith only [hC₃, hC₅]) (abs_nonneg W)
      linarith only [hL, hh]
    · have hh := (abs_sub ..).trans (add_le_add (h₃ (Z + W)) (h₃ (Z - W)))
      dsimp [C]
      linarith only [hh, hC₃, hC₄, hC₅]
  have hEven : |(f (Z + W) + f (Z - W)) / 2 - f Z| ≤ C * min (W ^ 2) 1 := by
    rw [mul_min_of_nonneg _ _ hC, mul_one]
    refine le_min ((symmetric_change hf hC₅ h₅ W Z).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hC₃, hC₄]) (sq_nonneg _)
    · have hh := (abs_add_le ..).trans (add_le_add (h₃ (Z + W)) (h₃ (Z - W)))
      refine (abs_sub ..).trans ?_
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hz := h₃ Z
      dsimp [C]
      linarith only [hh, hz, hC₄, hC₅]
  have he (u : ℝ) : d u = r ^ 3 * f (r * u) := siteDerivative_eq_scaled p 3 u
  rw [he, he, he, sqrt_siteWeight_eq, siteWeight_eq]
  change |(r ^ 3 * f (r * (z + y)) - r ^ 3 * f (r * (z - y))) / 2| ≤ _ ∧
    |(r ^ 3 * f (r * (z + y)) + r ^ 3 * f (r * (z - y))) / 2 - r ^ 3 * f Z| ≤ _
  rw [mul_add, mul_sub]
  change |(r ^ 3 * f (Z + W) - r ^ 3 * f (Z - W)) / 2| ≤ _ ∧
    |(r ^ 3 * f (Z + W) + r ^ 3 * f (Z - W)) / 2 - r ^ 3 * f Z| ≤ _
  have hr : 0 ≤ r ^ 3 := pow_nonneg (Real.sqrt_nonneg _) _
  change |(r ^ 3 * f (Z + W) - r ^ 3 * f (Z - W)) / 2| ≤ C * r ^ 3 * min |W| 1 ∧
    |(r ^ 3 * f (Z + W) + r ^ 3 * f (Z - W)) / 2 - r ^ 3 * f Z| ≤ C * r ^ 3 * min (W ^ 2) 1
  constructor
  · rw [← mul_sub, mul_div_assoc, abs_mul, abs_of_nonneg hr, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left hOdd hr
  · rw [← mul_add, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hr, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left hEven hr

end Phi44.Proofs.Entry
