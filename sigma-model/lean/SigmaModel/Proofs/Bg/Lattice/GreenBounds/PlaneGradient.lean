module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.GreenSymmetry
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.SliceEstimates
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.ContinuumSlice
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.DiscreteTaylor

/-!
# The leading plane Green gradient

The angular formula and its continuum limits prove L2597. A maximal
coordinate of the site is used in the angular integral.
-/

public section

open MeasureTheory Set

namespace SigmaModel.Bg.GreenBounds

private noncomputable def sliceErrorConstant : ℝ := 200 * (Real.exp 4 + 21) + 16000

private theorem slice_integral_error (m : ℝ) (hm : 0 < m) (F G : ℝ → ℝ)
    (hF : Measurable F) (hG : Integrable G)
    (hGbd : ∀ q, |G q| ≤ 1 / 2 * Real.exp (-m * |q|))
    (hbd : ∀ q, |q| ≤ Real.pi → q ≠ 0 →
      |F q - G q| ≤ ((Real.exp 4 + 21) * |q| + 4 * m * |q| ^ 2) *
        Real.exp (-(m / 10) * |q|)) :
    |(∫ q in Icc (-Real.pi) Real.pi, F q) - (∫ q, G q)| ≤ sliceErrorConstant / m ^ 2 := by
  let J := Icc (-Real.pi) Real.pi
  let H := J.indicator F
  let M (q : ℝ) := ((Real.exp 4 + 21) * |q| + 4 * m * |q| ^ 2) * Real.exp (-(m / 10) * |q|)
  obtain ⟨hM, heM⟩ := continuum_slice_error_majorant (Real.exp 4 + 21) m hm
  have hJ : MeasurableSet J := measurableSet_Icc
  have hmH : Measurable H := hF.indicator hJ
  have hdiff : ∀ᵐ q ∂(volume : Measure ℝ), ‖H q - G q‖ ≤ M q := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with q hq₀
    rw [Real.norm_eq_abs]
    by_cases hq : q ∈ J
    · change |J.indicator F q - G q| ≤ M q
      rw [indicator_of_mem hq]
      exact hbd q (abs_le.mpr hq) hq₀
    · change |J.indicator F q - G q| ≤ M q
      rw [indicator_of_notMem hq, zero_sub, abs_neg]
      have hq' : Real.pi < |q| := lt_of_not_ge (fun h => hq (abs_le.mp h))
      have hr : 0 ≤ |q| := abs_nonneg q
      have he : Real.exp (-m * |q|) ≤ Real.exp (-(m / 10) * |q|) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hm.le hr])
      refine (hGbd q).trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have hp := mul_nonneg (Real.exp_nonneg 4) hr
      have hh : 1 ≤ |q| := (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi).trans hq'.le
      nlinarith only [hp, hh, mul_nonneg hm.le (sq_nonneg |q|)]
  have hI : Integrable (fun q => H q - G q) := hM.mono'
    (hmH.aestronglyMeasurable.sub hG.aestronglyMeasurable) hdiff
  have hH : Integrable H := by
    convert hI.add hG using 1
    funext q
    exact (sub_add_cancel _ _).symm
  have hl := norm_integral_le_of_norm_le hM hdiff
  rw [integral_sub hH hG, integral_indicator hJ, Real.norm_eq_abs, heM] at hl
  exact hl

private theorem integrable_exp_trig (m n d : ℝ) (hm : 0 < m) (f : ℝ → ℝ)
    (hf : Continuous f) (hb : ∀ q, |f q| ≤ 1) :
    Integrable (fun q => -(d / 2) * (Real.exp (-m * |q|) * f (n * |q|))) := by
  apply ((integrable_exponential_abs hm).const_mul (|-(d / 2)|)).mono'
  · have he : Continuous (fun q : ℝ => Real.exp (-m * |q|)) := by fun_prop
    exact (continuous_const.mul (he.mul (hf.comp (by fun_prop)))).aestronglyMeasurable
  · filter_upwards with q
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg _) (hb _))
      (abs_nonneg _)

private theorem angular_continuum_bound (m n d : ℝ) (hm : 0 < m) (hd : |d| = 1)
    (F : ℝ → ℝ) (hF : Measurable F) (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ q, |f q| ≤ 1)
    (hbd : ∀ q, |q| ≤ Real.pi → q ≠ 0 →
      |F q - (-(d / 2) * (Real.exp (-m * |q|) * f (n * |q|)))| ≤
        ((Real.exp 4 + 21) * |q| + 4 * m * |q| ^ 2) * Real.exp (-(m / 10) * |q|)) :
    |(∫ q in Icc (-Real.pi) Real.pi, F q) -
      (∫ q, -(d / 2) * (Real.exp (-m * |q|) * f (n * |q|)))| ≤ sliceErrorConstant / m ^ 2 := by
  refine slice_integral_error m hm F _ hF (integrable_exp_trig m n d hm f hf hb) ?_ hbd
  intro q
  simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_div, hd,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg _) (hb _)) (by norm_num)

private theorem sliceMultiplier_measurable (m : ℝ) : Measurable (sliceMultiplier m) := by
  unfold sliceMultiplier
  have hA : Continuous (fun q : ℝ => Real.arsinh |Real.sin (q / 2)|) :=
    Real.continuous_arsinh.comp (by fun_prop)
  exact ((by fun_prop : Continuous
    (fun q : ℝ => Real.exp (-(2 * Real.arsinh |Real.sin (q / 2)|) * m))).measurable).div
      (by fun_prop)

private theorem normal_integral_bound (m n d : ℝ) (hm : 0 < m) (hd : |d| = 1) :
    let F (q : ℝ) := Real.cos (n * q) * (sliceMultiplier (m + d) q - sliceMultiplier m q)
    |(∫ q in Icc (-Real.pi) Real.pi, F q) + d * m / (m ^ 2 + n ^ 2)| ≤
      sliceErrorConstant / m ^ 2 := by
  intro F
  have hF : Measurable F :=
    (by fun_prop : Continuous (fun q : ℝ => Real.cos (n * q))).measurable.mul
    ((sliceMultiplier_measurable (m + d)).sub (sliceMultiplier_measurable m))
  have h := angular_continuum_bound m n d hm hd F hF Real.cos Real.continuous_cos
    (fun _ => Real.abs_cos_le_one _) (fun q hq hq₀ => normal_slice_error m n d q hm.le hd hq hq₀)
  rw [integral_const_mul, continuum_slice_cos hm n] at h
  convert h using 2
  ring

private theorem tangential_integral_bound (m n d : ℝ) (hm : 0 < m) (hd : |d| = 1) :
    let F (q : ℝ) := (Real.cos ((n + d) * q) - Real.cos (n * q)) * sliceMultiplier m q
    |(∫ q in Icc (-Real.pi) Real.pi, F q) + d * n / (m ^ 2 + n ^ 2)| ≤
      sliceErrorConstant / m ^ 2 := by
  intro F
  have hc : Continuous (fun q : ℝ => Real.cos ((n + d) * q) - Real.cos (n * q)) := by fun_prop
  have hF : Measurable F := hc.measurable.mul (sliceMultiplier_measurable m)
  have h := angular_continuum_bound m n d hm hd F hF Real.sin Real.continuous_sin
    (fun _ => Real.abs_sin_le_one _)
    (fun q hq hq₀ => tangential_slice_error m n d q hm.le hd hq hq₀)
  rw [integral_const_mul, continuum_slice_sin hm n] at h
  convert h using 2
  ring

private theorem abs_add_signed_unit (a δ : ℤ) (ha : a ≠ 0) (hδ : |δ| = 1) :
    ∃ d : ℝ, |d| = 1 ∧ |((a + δ : ℤ) : ℝ)| = |(a : ℝ)| + d ∧
      d * |(a : ℝ)| = (δ : ℝ) * (a : ℝ) := by
  have hδR : |(δ : ℝ)| = 1 := by exact_mod_cast hδ
  have hb := abs_le.mp hδ.le
  by_cases h : 0 < a
  · have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast h.le
    have h₂ : 0 ≤ (((a + δ : ℤ) : ℝ)) := by exact_mod_cast (show 0 ≤ a + δ by omega)
    refine ⟨δ, hδR, ?_, ?_⟩ <;> rw [abs_of_nonneg ha']
    · rw [abs_of_nonneg h₂, Int.cast_add]
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
    have h₂ : (((a + δ : ℤ) : ℝ)) ≤ 0 := by exact_mod_cast (show a + δ ≤ 0 by omega)
    refine ⟨-(δ : ℝ), by rw [abs_neg, hδR], ?_, ?_⟩ <;> rw [abs_of_nonpos ha']
    · rw [abs_of_nonpos h₂, Int.cast_add]
      ring
    · ring

private theorem plane_gradient_along_first_slice (x : Lattice) (hx : x 0 ≠ 0)
    (u : Fin 2 × Bool) :
    let q : ℝ := ∑ i, (signedStep u i : ℝ) * (x i : ℝ)
    |greenDiff [u] planeGreen x + q / (2 * Real.pi * latticeRadius x ^ 2)| ≤
      ((2 * Real.pi)⁻¹ * sliceErrorConstant) / |(x 0 : ℝ)| ^ 2 := by
  intro q
  let m : ℝ := |(x 0 : ℝ)|
  let n : ℝ := x 1
  have hm : 0 < m := abs_pos.mpr (by exact_mod_cast hx)
  let δ : ℤ := if u.2 then 1 else -1
  have hδ : |δ| = 1 := by
    unfold δ
    split_ifs <;> norm_num
  have hδR : |(δ : ℝ)| = 1 := by exact_mod_cast hδ
  have hR : latticeRadius x ^ 2 = m ^ 2 + n ^ 2 := by
    simp only [latticeRadius_sq, Fin.sum_univ_two, m, n, sq_abs]
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : greenDiff [u] planeGreen x =
      c * ∫ p in Icc (-Real.pi) Real.pi,
        Real.cos (((x + signedStep u) 1 : ℝ) * p) *
          sliceMultiplier |((x + signedStep u) 0 : ℝ)| p -
        Real.cos (n * p) * sliceMultiplier m p := planeGreen_sub_eq_slice _ _
  rcases u with ⟨i, b⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have hq : q = (δ : ℝ) * (x 0 : ℝ) := by
      dsimp [q]
      simp [signedStep_apply, δ]
    have h₀ : ((x + signedStep (0, b)) 0 : ℤ) = x 0 + δ := by
      simp [Pi.add_apply, signedStep_apply, δ]
    have h₁ : ((x + signedStep (0, b)) 1 : ℤ) = x 1 := by
      simp [Pi.add_apply, signedStep_apply]
    obtain ⟨d, hd, hd₀, hd₁⟩ := abs_add_signed_unit (x 0) δ hx hδ
    change |((x 0 + δ : ℤ) : ℝ)| = m + d at hd₀
    rw [h₀, h₁, hd₀] at hn
    rw [hn, hR, hq, ← hd₁]
    change |c * _ + d * m / (2 * Real.pi * (m ^ 2 + n ^ 2))| ≤ _
    rw [show d * m / (2 * Real.pi * (m ^ 2 + n ^ 2)) =
      c * (d * m / (m ^ 2 + n ^ 2)) by
        dsimp [c]
        field_simp [Real.pi_ne_zero, ne_of_gt (show 0 < m ^ 2 + n ^ 2 by positivity)],
      ← mul_add, abs_mul, abs_of_pos hc]
    rw [mul_div_assoc c]
    apply mul_le_mul_of_nonneg_left _ hc.le
    have hN := normal_integral_bound m n d hm hd
    refine (le_of_eq ?_).trans hN
    congr 3
    funext p
    change Real.cos (n * p) * sliceMultiplier (m + d) p -
        Real.cos (n * p) * sliceMultiplier m p =
      Real.cos (n * p) * (sliceMultiplier (m + d) p - sliceMultiplier m p)
    ring
  · have hq : q = (δ : ℝ) * n := by
      dsimp [q]
      simp [signedStep_apply, δ, n]
    have h₀ : ((x + signedStep (1, b)) 0 : ℤ) = x 0 := by
      simp [Pi.add_apply, signedStep_apply]
    have h₁ : ((x + signedStep (1, b)) 1 : ℤ) = x 1 + δ := by
      simp [Pi.add_apply, signedStep_apply, δ]
    rw [h₀, h₁, Int.cast_add] at hn
    rw [hn, hR, hq]
    change |c * _ + (δ : ℝ) * n / (2 * Real.pi * (m ^ 2 + n ^ 2))| ≤ _
    rw [show (δ : ℝ) * n / (2 * Real.pi * (m ^ 2 + n ^ 2)) =
      c * ((δ : ℝ) * n / (m ^ 2 + n ^ 2)) by
        dsimp [c]
        field_simp [Real.pi_ne_zero, ne_of_gt (show 0 < m ^ 2 + n ^ 2 by positivity)],
      ← mul_add, abs_mul, abs_of_pos hc]
    rw [mul_div_assoc c]
    apply mul_le_mul_of_nonneg_left _ hc.le
    have hT := tangential_integral_bound m n (δ : ℝ) hm hδR
    refine (le_of_eq ?_).trans hT
    congr 3
    funext p
    change Real.cos ((n + δ) * p) * sliceMultiplier m p -
        Real.cos (n * p) * sliceMultiplier m p =
      (Real.cos ((n + δ) * p) - Real.cos (n * p)) * sliceMultiplier m p
    ring

private theorem radius_swapCoords (x : Lattice) :
    latticeRadius (swapCoords x) = latticeRadius x := by
  have h : latticeRadius (swapCoords x) ^ 2 = latticeRadius x ^ 2 := by
    simp only [latticeRadius_sq, Fin.sum_univ_two, swapCoords, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_comm]
  nlinarith only [h, latticeRadius_nonneg (swapCoords x), latticeRadius_nonneg x]

private def swapStep (u : Fin 2 × Bool) : Fin 2 × Bool := (if u.1 = 0 then 1 else 0, u.2)

private theorem swapCoords_add_signedStep (u : Fin 2 × Bool) (x : Lattice) :
    swapCoords (x + signedStep u) = swapCoords x + signedStep (swapStep u) := by
  rcases u with ⟨i, b⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> ext j <;> fin_cases j <;>
    simp [swapStep, swapCoords, signedStep_apply]

private theorem gradient_swapCoords (u : Fin 2 × Bool) (x : Lattice) :
    greenDiff [swapStep u] planeGreen (swapCoords x) = greenDiff [u] planeGreen x := by
  change planeGreen (swapCoords x + signedStep (swapStep u)) - planeGreen (swapCoords x) =
    planeGreen (x + signedStep u) - planeGreen x
  rw [← swapCoords_add_signedStep, planeGreen_swapCoords, planeGreen_swapCoords]

private theorem dot_swapCoords (u : Fin 2 × Bool) (x : Lattice) :
    (∑ i, (signedStep (swapStep u) i : ℝ) * ((swapCoords x i : ℤ) : ℝ)) =
      ∑ i, (signedStep u i : ℝ) * (x i : ℝ) := by
  rcases u with ⟨i, b⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> simp [swapStep, swapCoords, signedStep_apply]

private theorem plane_gradient_max_first (x : Lattice) (hx : 1 ≤ latticeRadius x)
    (h : |(x 1 : ℝ)| ≤ |(x 0 : ℝ)|) (u : Fin 2 × Bool) :
    let q : ℝ := ∑ i, (signedStep u i : ℝ) * (x i : ℝ)
    |greenDiff [u] planeGreen x + q / (2 * Real.pi * latticeRadius x ^ 2)| ≤
      (4 * ((2 * Real.pi)⁻¹ * sliceErrorConstant)) / latticeRadius x ^ 2 := by
  intro q
  have hR : latticeRadius x ≤ 2 * |(x 0 : ℝ)| := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at hs
    rw [latticeRadius_sq, Fin.sum_univ_two, mul_pow, sq_abs]
    nlinarith only [hs, sq_nonneg (x 0 : ℝ)]
  have h₀ : x 0 ≠ 0 := by
    intro hn
    simp only [hn, Int.cast_zero, abs_zero, mul_zero] at hR
    linarith only [hR, hx]
  have hR₀ : 0 < latticeRadius x := by linarith
  have hpos : 0 < (2 * Real.pi)⁻¹ * sliceErrorConstant := by
    unfold sliceErrorConstant
    positivity
  refine (plane_gradient_along_first_slice x h₀ u).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs := pow_le_pow_left₀ (latticeRadius_nonneg x) hR 2
  rw [mul_pow] at hs
  exact (mul_le_mul_of_nonneg_left hs hpos.le).trans_eq (by ring)

/-- The leading term of each signed plane Green increment has a uniform quadratic error. -/
theorem plane_gradient_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Fin 2 × Bool) (x : Lattice), 1 ≤ latticeRadius x →
      let R := latticeRadius x
      let q : ℝ := ∑ i, (signedStep u i : ℝ) * (x i : ℝ)
      |greenDiff [u] planeGreen x + q / (2 * Real.pi * R ^ 2)| ≤ C / R ^ 2 := by
  refine ⟨4 * ((2 * Real.pi)⁻¹ * sliceErrorConstant), by unfold sliceErrorConstant; positivity, ?_⟩
  intro u x hx
  by_cases h : |(x 1 : ℝ)| ≤ |(x 0 : ℝ)|
  · exact plane_gradient_max_first x hx h u
  · have hx' : 1 ≤ latticeRadius (swapCoords x) := by rwa [radius_swapCoords]
    have h' : |((swapCoords x 1 : ℤ) : ℝ)| ≤ |((swapCoords x 0 : ℤ) : ℝ)| := le_of_not_ge h
    simpa only [radius_swapCoords, dot_swapCoords, gradient_swapCoords] using
      plane_gradient_max_first (swapCoords x) hx' h' (swapStep u)

end SigmaModel.Bg.GreenBounds
