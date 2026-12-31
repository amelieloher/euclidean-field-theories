module

public import YMFlow.M1.Proofs.Lift.Box
public import YMFlow.M1.Proofs.Lift.Grad
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.XU1

/-!
# Lift (ii): the sup bounds on `A` from a pointwise bound on the integrand (helper of Lift)

If `|L_i(k)| ≤ N ∏_α (1+ℓ|k_α|)⁻³` on `[-π,π]⁴` and `A_e = (2π)⁻⁴ Re ∫ e^{ik·x} L_i`, then
`|A_e| ≤ (2π)⁻⁴ N (2/ℓ)⁴` and `|A_{x+e_{i'},i} - A_{x,i}| ≤ (2π)⁻⁴ N ℓ⁻¹ (2/ℓ)⁴`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow MeasureTheory

theorem abs_mul_wt3_le {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℝ) : |u| * wt ℓ 3 u ≤ ℓ⁻¹ * wt ℓ 2 u := by
  unfold wt
  have h0 : 0 ≤ ℓ * |u| := mul_nonneg hℓ.le (abs_nonneg _)
  have hx : 0 < 1 + ℓ * |u| := by linarith
  have h1 : (ℓ * |u|) * (1 + ℓ * |u|)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hx]; linarith
  calc |u| * ((1 + ℓ * |u|)⁻¹) ^ 3 = ℓ⁻¹ * ((ℓ * |u|) * (1 + ℓ * |u|)⁻¹) * ((1 + ℓ * |u|)⁻¹) ^ 2 := by
        field_simp
    _ ≤ ℓ⁻¹ * 1 * ((1 + ℓ * |u|)⁻¹) ^ 2 := by gcongr
    _ = _ := by ring

theorem abs_mul_prod_wt3_le {ℓ : ℝ} (hℓ : 0 < ℓ) (k : Dir → ℝ) (i : Dir) :
    |k i| * ∏ α, wt ℓ 3 (k α) ≤ ℓ⁻¹ * ∏ α, wt ℓ 2 (k α) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun α => wt ℓ 3 (k α)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun α => wt ℓ 2 (k α)) (Finset.mem_univ i),
    ← mul_assoc, ← mul_assoc]
  refine mul_le_mul (abs_mul_wt3_le hℓ _) ?_ (Finset.prod_nonneg fun α _ => wt_nonneg hℓ.le _ _)
    (mul_nonneg (inv_nonneg.2 hℓ.le) (wt_nonneg hℓ.le _ _))
  exact Finset.prod_le_prod (fun α _ => wt_nonneg hℓ.le _ _) fun α _ => wt_anti hℓ.le (by norm_num) _

theorem norm_hvec_le_abs (k : Dir → ℝ) (i : Dir) : ‖hvec k i‖ ≤ |k i| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k i)
  rwa [Real.norm_eq_abs] at this

/-- The first sup bound. -/
theorem sup_bound {ℓ N : ℝ} (hℓ : 1 ≤ ℓ) (hN : 0 ≤ N) (L : (Dir → ℝ) → Dir → ℂ) (A : Field ℤ ℝ)
    (hA : ∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * L k e.2).re)
    (hL : ∀ᵐ k ∂(volume.restrict kbox), ∀ i, ‖L k i‖ ≤ N * ∏ α, wt ℓ 3 (k α)) (e : Link ℤ) :
    |A e| ≤ ((2 * Real.pi) ^ 4)⁻¹ * (N * (2 / ℓ) ^ 4) := by
  have hpi := Real.pi_pos
  have hℓ0 : 0 < ℓ := by linarith
  have hint : IntegrableOn (fun k : Dir → ℝ => N * ∏ α, (1 * wt ℓ 2 (k α))) kbox :=
    (integrableOn_box_prod hℓ0.le (fun _ => 1)).const_mul N
  have h1 : ‖∫ k in kbox, ewave k e.1 * L k e.2‖ ≤ ∫ k in kbox, N * ∏ α, (1 * wt ℓ 2 (k α)) := by
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [hL] with k hk
    rw [norm_mul, norm_ewave, one_mul]
    refine (hk e.2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hN
    simp only [one_mul]
    exact Finset.prod_le_prod (fun α _ => wt_nonneg hℓ0.le _ _) fun α _ =>
      wt_anti hℓ0.le (by norm_num) _
  have h2 : ∫ k in kbox, N * ∏ α, (1 * wt ℓ 2 (k α)) ≤ N * (2 / ℓ) ^ 4 := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hN
    refine (box_bound hℓ (fun _ => 1) (fun _ => zero_le_one)).trans (le_of_eq ?_)
    simp [div_pow]
  rw [hA e, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Complex.abs_re_le_norm _).trans (h1.trans h2)

/-- The second sup bound. -/
theorem diff_bound {ℓ N : ℝ} (hℓ : 1 ≤ ℓ) (hN : 0 ≤ N) (L : (Dir → ℝ) → Dir → ℂ) (A : Field ℤ ℝ)
    (hA : ∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * L k e.2).re)
    (hLint : ∀ i, IntegrableOn (fun k => L k i) kbox)
    (hL : ∀ᵐ k ∂(volume.restrict kbox), ∀ i, ‖L k i‖ ≤ N * ∏ α, wt ℓ 3 (k α))
    (x : Pt ℤ) (i i' : Dir) :
    |A (x + unit i', i) - A (x, i)| ≤ ((2 * Real.pi) ^ 4)⁻¹ * (N * (ℓ⁻¹ * (2 / ℓ) ^ 4)) := by
  have hpi := Real.pi_pos
  have hℓ0 : 0 < ℓ := by linarith
  have hint : IntegrableOn (fun k : Dir → ℝ => N * (ℓ⁻¹ * ∏ α, (1 * wt ℓ 2 (k α)))) kbox :=
    ((integrableOn_box_prod hℓ0.le (fun _ => 1)).const_mul ℓ⁻¹).const_mul N
  have hD : A (x + unit i', i) - A (x, i) = ((2 * Real.pi) ^ 4)⁻¹ *
      (∫ k in kbox, (ewave k (x + unit i') * L k i - ewave k x * L k i)).re := by
    rw [hA, hA, integral_sub (Lib.Torus.integrable_ewave_mul (hLint i) _) (Lib.Torus.integrable_ewave_mul (hLint i) _),
      Complex.sub_re]
    simp only
    ring
  have h1 : ‖∫ k in kbox, (ewave k (x + unit i') * L k i - ewave k x * L k i)‖ ≤
      ∫ k in kbox, N * (ℓ⁻¹ * ∏ α, (1 * wt ℓ 2 (k α))) := by
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [hL] with k hk
    have e2 : ewave k (x + unit i') * L k i - ewave k x * L k i =
        ewave k x * hvec k i' * L k i := by
      rw [ewave_add, Lib.Torus.ewave_unit_Legendre]; ring
    rw [e2, norm_mul, norm_mul, norm_ewave, one_mul]
    calc ‖hvec k i'‖ * ‖L k i‖ ≤ |k i'| * (N * ∏ α, wt ℓ 3 (k α)) :=
          mul_le_mul (norm_hvec_le_abs k i') (hk i) (norm_nonneg _) (abs_nonneg _)
      _ = N * (|k i'| * ∏ α, wt ℓ 3 (k α)) := by ring
      _ ≤ N * (ℓ⁻¹ * ∏ α, wt ℓ 2 (k α)) :=
          mul_le_mul_of_nonneg_left (abs_mul_prod_wt3_le hℓ0 k i') hN
      _ = _ := by simp only [one_mul]
  have h2 : ∫ k in kbox, N * (ℓ⁻¹ * ∏ α, (1 * wt ℓ 2 (k α))) ≤ N * (ℓ⁻¹ * (2 / ℓ) ^ 4) := by
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hℓ0.le)) hN
    refine (box_bound hℓ (fun _ => 1) (fun _ => zero_le_one)).trans (le_of_eq ?_)
    simp [div_pow]
  rw [hD, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Complex.abs_re_le_norm _).trans (h1.trans h2)

end YMFlow.M1.Lift

end
