module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian decay of heat-kernel derivatives

The quadratic exponent has derivatives only through order two. A part of the
Gaussian factor absorbs the polynomial bound from the chain rule.
-/

public section

open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.KernelProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain-rule bound for the exponential in terms of bounds on its inner derivatives. -/
theorem norm_iteratedFDeriv_exp_le {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) (x : E) {D : ℝ}
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (fun y => Real.exp (f y)) x‖ ≤
      k.factorial * Real.exp (f x) * D ^ k := by
  refine norm_iteratedFDeriv_comp_le (g := Real.exp) Real.contDiff_exp hf
    (by exact_mod_cast le_top) x (fun i _ => ?_) hD
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem norm_iteratedFDeriv_norm_sq_le (x : Plane) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : Plane => ‖y‖ ^ 2) x‖ ≤ 2 * (1 + ‖x‖) ^ 2 := by
  have hx := norm_nonneg x
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_norm_sq]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
      norm_num
      nlinarith
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      let L : Plane →L[ℝ] Plane →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
      have he : (2 • ⇑(innerSL ℝ (E := Plane))) = ⇑L := by
        ext y z
        simp only [L, Pi.smul_apply, smul_apply, two_smul]
      rw [he, show fderiv ℝ (⇑L) = (fun _ => L) from funext fun _ => L.fderiv]
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        dsimp only [L]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hn : ‖innerSL ℝ (E := Plane)‖ ≤ 1 := norm_innerSL_le ℝ
        nlinarith
      | succ k =>
        rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        positivity

/-- All derivatives of the planar heat kernel have a Gaussian majorant,
uniformly for durations in the prescribed compact interval. -/
theorem exists_heat_deriv_bound (j : ℕ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ C ≥ 0, ∀ {τ : ℝ}, τ₀ ≤ τ → τ ≤ 1 → ∀ x : Plane, ∀ k ≤ j,
      ‖iteratedFDeriv ℝ k (heatKernel τ) x‖ ≤ C * Real.exp (-‖x‖ ^ 2 / 4) := by
  let M := max 1 τ₀⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  let C := (2 * Real.pi * τ₀)⁻¹ * ((j.factorial : ℝ) * M ^ j) *
    ((8 : ℝ) ^ j * (j.factorial : ℝ) * Real.exp (1 / 4))
  refine ⟨C, by dsimp [C, M]; positivity, ?_⟩
  intro τ hτ hτ₁ x k hk
  have ht := hτ₀.trans_le hτ
  let q (y : Plane) := (-(2 * τ)⁻¹ : ℝ) • ‖y‖ ^ 2
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun y : Plane => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := hnorm.const_smul _
  have heat_eq : heatKernel τ = fun y => (2 * Real.pi * τ)⁻¹ • Real.exp (q y) := by
    funext y
    simp only [heatKernel, q, smul_eq_mul]
    ring_nf
  let W := (1 + ‖x‖) ^ 2
  have hW : 1 ≤ W := by
    dsimp only [W]
    nlinarith [norm_nonneg x]
  have hD (i : ℕ) (hi₁ : 1 ≤ i) (_hi₂ : i ≤ k) :
      ‖iteratedFDeriv ℝ i q x‖ ≤ (M * W) ^ i := by
    rw [show q = (fun y : Plane => (-(2 * τ)⁻¹ : ℝ) • ‖y‖ ^ 2) from rfl,
      iteratedFDeriv_const_smul_apply' (hnorm.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * τ)⁻¹)]
    have hi := norm_iteratedFDeriv_norm_sq_le x i
    have hMW : 1 ≤ M * W := one_le_mul_of_one_le_of_one_le hM hW
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    have he : (2 * τ)⁻¹ * (2 * W) = τ⁻¹ * W := by
      field_simp
    rw [he]
    have hτM : τ⁻¹ ≤ M := (inv_anti₀ hτ₀ hτ).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hτM (zero_le_one.trans hW)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hMW hi₁)
  rw [heat_eq, iteratedFDeriv_const_smul_apply' (hq.exp.of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi * τ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_exp_le hq k x hD) (by positivity)).trans ?_
  have hqle : q x ≤ -‖x‖ ^ 2 / 2 := by
    change -(2 * τ)⁻¹ * ‖x‖ ^ 2 ≤ -‖x‖ ^ 2 / 2
    have hr : (2 : ℝ)⁻¹ ≤ (2 * τ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg ‖x‖)]
  have hw : W ≤ 2 * (1 + ‖x‖ ^ 2) := by
    dsimp only [W]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hfac : (k.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hk
  have hpoly : W ^ k ≤ (8 : ℝ) ^ j * (j.factorial : ℝ) *
      Real.exp ((1 + ‖x‖ ^ 2) / 4) := by
    calc
      W ^ k ≤ W ^ j := pow_le_pow_right₀ hW hk
      _ ≤ (8 * ((1 + ‖x‖ ^ 2) / 4)) ^ j := by
        apply pow_le_pow_left₀ (zero_le_one.trans hW)
        linarith
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp
          (Real.pow_div_factorial_le_exp ((1 + ‖x‖ ^ 2) / 4) (by positivity) j) |>.trans_eq (mul_comm _ _)
  have hpre : (2 * Real.pi * τ)⁻¹ ≤ (2 * Real.pi * τ₀)⁻¹ := by
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hτ (by positivity))
  calc
    _ = (2 * Real.pi * τ)⁻¹ * ((k.factorial : ℝ) * M ^ k) *
        (W ^ k * Real.exp (q x)) := by rw [mul_pow]; ring
    _ ≤ (2 * Real.pi * τ₀)⁻¹ * ((j.factorial : ℝ) * M ^ j) *
        (((8 : ℝ) ^ j * (j.factorial : ℝ) * Real.exp ((1 + ‖x‖ ^ 2) / 4)) *
          Real.exp (-‖x‖ ^ 2 / 2)) := by
      gcongr
    _ = C * Real.exp (-‖x‖ ^ 2 / 4) := by
      dsimp only [C]
      rw [mul_assoc ((8 : ℝ) ^ j * (j.factorial : ℝ)), ← Real.exp_add]
      rw [show (1 + ‖x‖ ^ 2) / 4 + -‖x‖ ^ 2 / 2 = 1 / 4 + -‖x‖ ^ 2 / 4 by ring,
        Real.exp_add]
      ring

end KPZ.Foundations.KernelProof
