module

public import KPZ.Proofs.Foundations.FormBound.SplitStep

/-!
# Gaussian bounds for the split-step error

A Gaussian at twice the time absorbs the displacement from its mean.
Halving the drift at the wider time keeps the same mean.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.FormBound

private theorem heat_factor {s : ℝ} (hs : 0 < s) (a : Plane) :
    heatKernel s a = (2 * Real.exp (- (‖a‖ ^ 2 / (4 * s)))) * heatKernel (2 * s) a := by
  unfold heatKernel
  have he : -‖a‖ ^ 2 / (2 * s) =
      -(‖a‖ ^ 2 / (4 * s)) + -‖a‖ ^ 2 / (2 * (2 * s)) := by
    ring
  rw [he, Real.exp_add]
  have hsπ : (2 * Real.pi * s) ≠ 0 := by positivity
  have hz : (2 * Real.pi * s)⁻¹ = 2 * (2 * Real.pi * (2 * s))⁻¹ := by
    field_simp
  rw [hz]
  ring

public theorem freeDensity_widen {n : ℕ} (α : Fin n → Plane) {s : ℝ} (hs : 0 < s)
    (x y : Fin n → Plane) :
    freeDensity α s x y ≤ ENNReal.ofReal ((2 : ℝ) ^ n) *
      freeDensity ((2⁻¹ : ℝ) • α) (2 * s) x y := by
  let a := y - x - s • α
  have ha (i : Fin n) : y i - x i - (2 * s) • (((2⁻¹ : ℝ) • α) i) = a i := by
    simp only [a, Pi.sub_apply, Pi.smul_apply, smul_smul]
    rw [show 2 * s * (2⁻¹ : ℝ) = s by ring]
  have hm (i : Fin n) : ENNReal.ofReal (heatKernel s (a i)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (heatKernel (2 * s) (a i)) := by
    rw [heat_factor hs, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hh : 0 ≤ heatKernel (2 * s) (a i) := by unfold heatKernel; positivity
    have he : Real.exp (-(‖a i‖ ^ 2 / (4 * s))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_right he hh]
  unfold freeDensity
  simp_rw [ha, ← show ∀ i, a i = y i - x i - s • α i from fun _ => rfl]
  refine (Finset.prod_le_prod fun i _ => hm i).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

public theorem displacement_freeDensity {n : ℕ} (α : Fin n → Plane) {s : ℝ} (hs : 0 < s)
    (x y : Fin n → Plane) :
    ENNReal.ofReal ‖y - x‖ * freeDensity α s x y ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * (2 * Real.sqrt s + s * ‖α‖)) *
        freeDensity ((2⁻¹ : ℝ) • α) (2 * s) x y := by
  let a := y - x - s • α
  let A : ℝ := ∑ i, ‖a i‖ ^ 2 / (4 * s)
  let q := freeDensity ((2⁻¹ : ℝ) • α) (2 * s) x y
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have ha (i : Fin n) : y i - x i - (2 * s) • (((2⁻¹ : ℝ) • α) i) = a i := by
    simp only [a, Pi.sub_apply, Pi.smul_apply, smul_smul]
    rw [show 2 * s * (2⁻¹ : ℝ) = s by ring]
  have hq : freeDensity α s x y = ENNReal.ofReal ((2 : ℝ) ^ n * Real.exp (-A)) * q := by
    unfold q freeDensity
    simp_rw [ha, ← show ∀ i, a i = y i - x i - s • α i from fun _ => rfl]
    have hf (i : Fin n) : ENNReal.ofReal (heatKernel s (a i)) =
        ENNReal.ofReal (2 * Real.exp (-(‖a i‖ ^ 2 / (4 * s)))) *
          ENNReal.ofReal (heatKernel (2 * s) (a i)) := by
      rw [← ENNReal.ofReal_mul (by positivity), heat_factor hs]
    simp_rw [hf]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hnorm : ‖a‖ ≤ 2 * Real.sqrt s * Real.exp A := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hAi : ‖a i‖ ^ 2 / (4 * s) ≤ A :=
      Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2 / (4 * s))
        (fun _ _ => by positivity) (Finset.mem_univ i)
    let d := 2 * Real.sqrt s
    have hd : 0 < d := by dsimp [d]; positivity
    have hd₂ : d ^ 2 = 4 * s := by
      dsimp [d]
      rw [mul_pow, Real.sq_sqrt hs.le]
      ring
    have hb : (‖a i‖ / d) ^ 2 ≤ A := by rwa [div_pow, hd₂]
    have hc : ‖a i‖ / d ≤ 1 + A := by
      nlinarith only [hb, sq_nonneg (‖a i‖ / d - 1)]
    have hx : 1 + A ≤ Real.exp A := by simpa only [add_comm] using Real.add_one_le_exp A
    simpa only [d, mul_comm (Real.exp A)] using (div_le_iff₀ hd).mp (hc.trans hx)
  have hy : ‖y - x‖ ≤ ‖a‖ + s * ‖α‖ := by
    have he : y - x = a + s • α := by dsimp [a]; abel
    conv_lhs => rw [he]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.le] using norm_add_le a (s • α)
  rw [hq, ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hex : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA)
  have h1 := mul_le_mul_of_nonneg_right (hy.trans (add_le_add hnorm le_rfl))
    (Real.exp_pos (-A)).le
  have h2 := mul_le_mul_of_nonneg_left hex (show 0 ≤ s * ‖α‖ by positivity)
  have he : Real.exp A * Real.exp (-A) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : ‖y - x‖ * Real.exp (-A) ≤ 2 * Real.sqrt s + s * ‖α‖ := by
    calc
      _ ≤ (2 * Real.sqrt s * Real.exp A + s * ‖α‖) * Real.exp (-A) := h1
      _ = 2 * Real.sqrt s + (s * ‖α‖) * Real.exp (-A) := by rw [add_mul, mul_assoc, he, mul_one]
      _ ≤ _ := by simpa only [mul_one] using add_le_add (le_refl (2 * Real.sqrt s)) h2
  convert mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2 : ℝ) ^ n by positivity) using 1; ring

end KPZ.Foundations.FormBound
