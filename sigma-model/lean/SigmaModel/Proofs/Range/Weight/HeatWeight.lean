module

public import SigmaModel.Proofs.Range.Weight.Norms

/-! RelaxHeatWeight, P2:L6567–6586. Interpolate the spectral energy and the
off-support estimate using the pointwise geometric mean inequality. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.RangeWeight

private theorem scalar_weight {c h ell v t : ℝ} (_hc : 0 ≤ c) (hc' : c ≤ 1 / 4)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (ht : 0 ≤ t) (r : ℕ) :
    Real.exp (c * h * t / 2 + c * (r : ℝ) / (2 * ell) - v * t) ^ 2 ≤
      Real.exp (h * t) * Real.exp (-v * t) ^ 2 + 2 +
      2 * Real.exp (-h * t / 2) * (Real.exp ((c / ell) * r) - 1) ^ 2 := by
  let a := Real.exp (h * t / 2 - v * t)
  let b := Real.exp (-h * t / 4 - v * t)
  let z := Real.exp ((c / ell) * r)
  have ha : a ^ 2 = Real.exp (h * t) * Real.exp (-v * t) ^ 2 := by
    dsimp [a]
    simp only [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hb : b ^ 2 ≤ Real.exp (-h * t / 2) := by
    dsimp [b]
    rw [pow_two, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hv ht]
  have hb' : b ^ 2 ≤ 1 :=
    hb.trans (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hh ht]))
  calc
    _ ≤ a * (b * z) := by
      dsimp [a, b, z]
      simp only [pow_two, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc' hh) ht
      linarith [show c * (r : ℝ) / (2 * ell) * 2 = (c / ell) * r by ring]
    _ ≤ a ^ 2 + (b * z) ^ 2 := by nlinarith [sq_nonneg (a - b * z)]
    _ ≤ a ^ 2 + 2 * b ^ 2 + 2 * b ^ 2 * (z - 1) ^ 2 := by
      have hz : z ^ 2 ≤ 2 + 2 * (z - 1) ^ 2 := by nlinarith [sq_nonneg (z - 2)]
      nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg b)]
    _ ≤ _ := by
      rw [ha]
      dsimp [z]
      nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (z - 1))]

private theorem weighted_bound {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)}
    (r : ι → ℕ) (d : FormL2 μ) {c h ell v t : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 4) (hh : 0 ≤ h) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    relaxWeightedEnergy r c h ell v (fun _ => d) t ≤
      ENNReal.ofReal (Real.exp (h * t) * ‖(Real.exp (-v * t) : ℂ) • d‖ ^ 2) +
      ENNReal.ofReal (2 * ‖d‖ ^ 2) +
      ENNReal.ofReal (2 * Real.exp (-h * t / 2)) *
        rangeWeightedNorm (fun x => Real.exp ((c / ell) * r x) - 1) d ^ 2 := by
  let w := fun x : ι => Real.exp ((c / ell) * r x) - 1
  let A := Real.exp (h * t) * Real.exp (-v * t) ^ 2
  let B := 2 * Real.exp (-h * t / 2)
  have hm : Measurable (fun z : Config ι n × ι => ENNReal.ofReal (‖d z‖ ^ 2)) :=
    (Lp.stronglyMeasurable d).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hw : Measurable (fun z : Config ι n × ι => ENNReal.ofReal (‖w z.2 • d z‖ ^ 2)) :=
    ((((measurable_of_countable w).comp measurable_snd).smul
      (Lp.stronglyMeasurable d).measurable).norm.pow_const 2).ennreal_ofReal
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfirst : Real.exp (h * t) * ‖(Real.exp (-v * t) : ℂ) • d‖ ^ 2 =
      A * ‖d‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
    dsimp [A]
    ring
  have hmA : Measurable (fun z : Config ι n × ι =>
      ENNReal.ofReal A * ENNReal.ofReal (‖d z‖ ^ 2)) := measurable_const.mul hm
  have hm2 : Measurable (fun z : Config ι n × ι =>
      ENNReal.ofReal 2 * ENNReal.ofReal (‖d z‖ ^ 2)) := measurable_const.mul hm
  have hmA2 : Measurable (fun z : Config ι n × ι =>
      ENNReal.ofReal A * ENNReal.ofReal (‖d z‖ ^ 2) +
      ENNReal.ofReal 2 * ENNReal.ofReal (‖d z‖ ^ 2)) := hmA.add hm2
  unfold relaxWeightedEnergy
  rw [weighted_sq_integral, hfirst, ENNReal.ofReal_mul hA,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), lp_sq_integral,
    weighted_sq_integral, ← lintegral_const_mul _ hw, ← lintegral_const_mul _ hm,
    ← lintegral_const_mul _ hm, ← lintegral_add_left hmA,
    ← lintegral_add_left hmA2]
  apply lintegral_mono
  intro z
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs := mul_le_mul_of_nonneg_right (scalar_weight (ell := ell) hc hc' hh hv ht (r z.2))
    (sq_nonneg ‖d z‖)
  dsimp [A, B, w] at *
  nlinarith only [hs]

private theorem choose_scale (K : ℝ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ K * c ^ 2 ≤ 1 / 4 := by
  let c := (4 * (K + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have h : c ≤ 1 / 4 := by
    dsimp [c]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hKc : K * c ≤ 1 := by
    dsimp [c]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨c, hc, h, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hKc hc.le]

end SigmaModel.RangeWeight

namespace SigmaModel

open RangeWeight

theorem RelaxHeatWeight.proof : RelaxHeatWeight.Stmt := by
  intro K hK
  obtain ⟨c, hc, hc', hKc⟩ := choose_scale K hK
  refine ⟨c, 4, hc, by norm_num, ?_⟩
  intro ι _ _ _ n μ β g v hβ hg _ hv hh r f U hU hoff hzero hspec
  let h := g + v
  let ell := relaxHeatLength β g v
  let α := c / ell
  let k := K * β * α ^ 2
  have hell : 1 ≤ ell := le_max_left _ _
  have hell' : 0 < ell := by linarith
  have hα : 0 ≤ α := div_nonneg hc.le hell'.le
  have hα' : α ≤ 1 := (div_le_iff₀ hell').2 (by linarith)
  have hsqrt : √(β / h) ≤ ell := le_max_right _ _
  have hβell : β ≤ h * ell ^ 2 := by
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rw [Real.sq_sqrt (div_nonneg hβ.le hh.le)] at hs
    exact (div_le_iff₀ hh).1 hs |>.trans_eq (mul_comm _ _)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk' : k ≤ h / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hβell (show 0 ≤ K * c ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hKc (show 0 ≤ h * ell ^ 2 by positivity)
    dsimp [k, α]
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hell')]
    nlinarith only [h1, h2]
  let E0 := fun t : ℝ => ‖U t‖ ^ 2
  let E1 := fun t : ℝ => Real.exp (h * t) * ‖(Real.exp (-v * t) : ℂ) • U t‖ ^ 2
  let E2 := fun t : ℝ => (h / 2) * Real.exp (-(h / 4) * t) * ‖f‖ ^ 2
  have hE2 : IntegrableOn E2 (Set.Ioi 0) := by
    have hi := integrableOn_exp_mul_Ioi (a := -(h / 4)) (by linarith) 0
    exact (hi.const_mul (h / 2)).mul_const (‖f‖ ^ 2)
  have hE2int : (∫ t in Set.Ioi (0 : ℝ), E2 t) = 2 * ‖f‖ ^ 2 := by
    dsimp [E2]
    rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp only [mul_zero, Real.exp_zero]
    have hn : h ≠ 0 := ne_of_gt hh
    field_simp [hn]
    ring
  have hE0 : IntegrableOn E0 (Set.Ioi 0) := hzero.1
  have hE1 : IntegrableOn E1 (Set.Ioi 0) := hspec.1
  let M := fun t => E1 t + 2 * E0 t + E2 t
  have hM : IntegrableOn M (Set.Ioi 0) := (hE1.add (hE0.const_mul 2)).add hE2
  have hMnonneg (t : ℝ) : 0 ≤ M t := by dsimp [M, E1, E0, E2]; positivity
  refine ⟨energy_aemeasurable r c h ell v U hU.1, ?_⟩
  calc
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (M t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hb := weighted_bound r (U t) hc.le hc' hh.le hv ht'.le (ell := ell)
      have ho := hoff α t hα hα' ht'
      have hr : 2 * Real.exp (-h * t / 2) * (k * Real.exp (k * t) * ‖f‖ ^ 2) ≤
          E2 t := by
        have he : Real.exp (-h * t / 2) * Real.exp (k * t) ≤
            Real.exp (-(h / 4) * t) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hk' ht'.le])
        dsimp [E2]
        calc
          _ = (2 * k) * (Real.exp (-h * t / 2) * Real.exp (k * t)) * ‖f‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) he (by positivity) (by positivity)) (sq_nonneg _)
      refine hb.trans ?_
      change ENNReal.ofReal (E1 t) + ENNReal.ofReal (2 * E0 t) + _ ≤ _
      rw [show M t = E1 t + 2 * E0 t + E2 t from rfl,
        ENNReal.ofReal_add (by positivity : 0 ≤ E1 t + 2 * E0 t)
          (by dsimp [E2]; positivity),
        ENNReal.ofReal_add (by dsimp [E1]; positivity) (by dsimp [E0]; positivity)]
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_left ho (by positivity)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hr
    _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), M t) :=
      (ofReal_integral_eq_lintegral_ofReal hM (Eventually.of_forall hMnonneg)).symm
    _ ≤ ENNReal.ofReal (4 * ‖f‖ ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      change (∫ t in Set.Ioi (0 : ℝ), (E1 + (fun t => 2 * E0 t)) t + E2 t) ≤ _
      rw [integral_add (hE1.add (hE0.const_mul 2)) hE2]
      change (∫ t in Set.Ioi (0 : ℝ), E1 t + 2 * E0 t) + _ ≤ _
      rw [integral_add hE1 (hE0.const_mul 2), integral_const_mul, hE2int]
      linarith [hspec.2, hzero.2]

end SigmaModel
