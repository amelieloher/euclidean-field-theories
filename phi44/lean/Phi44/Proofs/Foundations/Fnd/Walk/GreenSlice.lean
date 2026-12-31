module

public import Phi44.Defs.P1.LatticeOps
public import Phi44.Proofs.Foundations.Fnd.Walk.Symbol
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-coordinate Fourier inversion of the lattice Green function

The Green function in paper lines 792–795 reduces to a three-dimensional
integral by evaluating the resolvent integral in one coordinate.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace Phi44.Proofs

private theorem measurable_dispersion_inv : Measurable (fun p : Fin 4 → ℝ => (walkDispersion p)⁻¹) := by
  apply Measurable.inv
  unfold walkDispersion
  fun_prop

private theorem pi_norm_sq_le_sum_sq (p : Fin 4 → ℝ) :
    ‖p‖ ^ 2 ≤ ∑ i, p i ^ 2 := by
  have hn : ‖p‖ ≤ Real.sqrt (∑ i, p i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have hi := Finset.single_le_sum (f := fun j => p j ^ 2)
      (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi
  calc
    ‖p‖ ^ 2 ≤ (Real.sqrt (∑ i, p i ^ 2)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The reciprocal dispersion is integrable in four dimensions. -/
private theorem integrable_inv_dispersion_brillouin :
    IntegrableOn (fun p => (walkDispersion p)⁻¹) (univ.pi fun _ : Fin 4 => Ico (-π) π) := by
  let box : Set (Fin 4 → ℝ) := univ.pi fun _ => Ico (-π) π
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  change IntegrableOn _ box
  suffices hi : IntegrableOn (fun p => (walkDispersion p)⁻¹) (box ∩ Metric.ball 0 (π + 1)) by
    refine hi.mono_set (fun p hp => ⟨hp, ?_⟩)
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i => ?_) (by linarith)
    have hpi := mem_univ_pi.mp hp i
    exact abs_le.mpr ⟨hpi.1, hpi.2.le⟩
  let μ : Measure (Fin 4 → ℝ) := volume
  have hmodel : IntegrableOn (fun p : Fin 4 → ℝ => (π ^ 2 / 4) * ‖p‖ ^ (-(2 : ℝ)))
      (Metric.ball 0 (π + 1)) μ := by
    apply integrableOn_ball_of_norm_le_rpow (α := (2 : ℝ)) (by simp [hdim]) (by norm_num [hdim])
    · filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity)]
    · exact (by fun_prop : Measurable (fun p : Fin 4 → ℝ =>
        (π ^ 2 / 4) * ‖p‖ ^ (-(2 : ℝ)))).aestronglyMeasurable
  apply (hmodel.mono_set inter_subset_right).mono' measurable_dispersion_inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := μ) (hbox.inter Metric.isOpen_ball.measurableSet),
    ae_restrict_of_ae (Measure.ae_ne μ (0 : Fin 4 → ℝ))] with p hp hp0
  have hpπ (i : Fin 4) : |p i| ≤ π :=
    abs_le.mpr ⟨(mem_univ_pi.mp hp.1 i).1, (mem_univ_pi.mp hp.1 i).2.le⟩
  have hc : 0 < 4 / π ^ 2 := by positivity
  have hl : (4 / π ^ 2) * ‖p‖ ^ 2 ≤ walkDispersion p :=
    (mul_le_mul_of_nonneg_left (pi_norm_sq_le_sum_sq p) hc.le).trans
      (mul_sum_sq_le_walkDispersion p hpπ)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (walkDispersion_nonneg p))]
  calc
    (walkDispersion p)⁻¹ ≤ ((4 / π ^ 2) * ‖p‖ ^ 2)⁻¹ :=
      inv_anti₀ (mul_pos hc (pow_pos (norm_pos_iff.mpr hp0) _)) hl
    _ = _ := by
      rw [Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, mul_inv, inv_div]

/-- Every Green-function integral has an integrable integrand. -/
private theorem walk_integrable_green_integrand (x : Site) :
    IntegrableOn (fun p => Real.cos (∑ i, p i * x i) / walkDispersion p)
      (univ.pi fun _ : Fin 4 => Ico (-π) π) := by
  have hc : Continuous (fun p : Fin 4 → ℝ => Real.cos (∑ i, p i * x i)) := by fun_prop
  refine integrable_inv_dispersion_brillouin.mono'
    (hc.measurable.div (by unfold walkDispersion; fun_prop)).aestronglyMeasurable ?_
  filter_upwards with p
  rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (inv_nonneg.mpr (walkDispersion_nonneg p))]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (walkDispersion_nonneg p)) (Real.abs_cos_le_one _)


private theorem latticeGreen_angular_inversion (x : Site) :
    latticeGreen x = ((2 * π) ^ 4)⁻¹ *
      ∫ p in (univ.pi fun _ : Fin 4 => Ico (-π) π),
        Real.cos (∑ i, p i * (x i : ℝ)) / walkDispersion p := by
  have hbox : (univ.pi fun _ : Fin 4 => Ico (-π) π) =ᵐ[volume] brillouinZone :=
    Measure.univ_pi_Ico_ae_eq_Icc
  rw [latticeGreen, ← Measure.restrict_congr_set hbox, inv_pow]
  simp only [latticeSymbol, walkDispersion_eq_sum_cos, momentumDot]

private theorem angularCosIntegral (c : ℝ) (n : ℤ) :
    (∫ t in Ico (-π) π, cos (c + (n : ℝ) * t)) =
      if n = 0 then 2 * π * cos c else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [measureReal_def, Real.volume_Ico, Real.pi_pos.le, two_mul]
  · have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [ite_eq_right hn, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => sin (c + (n : ℝ) * t) / n)
        (cos (c + (n : ℝ) * t)) t := by
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hn'] using
        (((hasDerivAt_id t).const_mul (n : ℝ)).const_add c).sin.div_const (n : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [sin_add, mul_neg, sin_int_mul_pi, cos_neg]

private theorem angularStencil (a c : ℝ) (ha : 0 < a) :
    let u (n : ℤ) := ∫ t in Ico (-π) π, cos (c + (n : ℝ) * t) / (a + 2 - 2 * cos t)
    ∀ n : ℤ, (a + 2) * u n - u (n + 1) - u (n - 1) =
      if n = 0 then 2 * π * cos c else 0 := by
  dsimp only
  intro n
  let f (z : ℤ) (t : ℝ) := cos (c + (z : ℝ) * t) / (a + 2 - 2 * cos t)
  have hd (t : ℝ) : 0 < a + 2 - 2 * cos t := by linarith [cos_le_one t]
  have hi (z : ℤ) : IntegrableOn (f z) (Ico (-π) π) := by
    have hc : Continuous (f z) := Continuous.div (by fun_prop)
      (by fun_prop) fun t => (hd t).ne'
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  change (a + 2) * (∫ t in Ico (-π) π, f n t) - (∫ t in Ico (-π) π, f (n + 1) t) -
    (∫ t in Ico (-π) π, f (n - 1) t) = _
  have hm : IntegrableOn (fun t => (a + 2) * f n t - f (n + 1) t) (Ico (-π) π) :=
    ((hi n).const_mul _).sub (hi _)
  rw [← integral_const_mul, ← integral_sub ((hi n).const_mul _) (hi (n + 1)),
    ← integral_sub hm (hi (n - 1)), ← angularCosIntegral c n]
  apply integral_congr_ae
  filter_upwards with t
  change (a + 2) * f n t - f (n + 1) t - f (n - 1) t = _
  have hs : c + ((n + 1 : ℤ) : ℝ) * t = (c + (n : ℝ) * t) + t := by push_cast; ring
  have ht : c + ((n - 1 : ℤ) : ℝ) * t = (c + (n : ℝ) * t) - t := by push_cast; ring
  dsimp only [f]
  rw [hs, ht, cos_add (c + (n : ℝ) * t) t, cos_sub]
  field_simp [(hd t).ne']
  ring

private theorem expAbsStencil (k : ℝ) (n : ℤ) :
    2 * cosh k * exp (-k * |(n : ℝ)|) -
      exp (-k * |((n + 1 : ℤ) : ℝ)|) - exp (-k * |((n - 1 : ℤ) : ℝ)|) =
      if n = 0 then 2 * sinh k else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_right hn.ne]
    have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn.le
    have hp : ((n + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show n + 1 ≤ 0 by omega)
    have hm : ((n - 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show n - 1 ≤ 0 by omega)
    rw [abs_of_nonpos hn', abs_of_nonpos hp, abs_of_nonpos hm, Int.cast_add, Int.cast_sub,
      Int.cast_one, cosh_eq]
    ring_nf
    simp only [exp_add, exp_neg]
    ring
  · simp [cosh_eq, sinh_eq]
    ring
  · rw [ite_eq_right hn.ne']
    have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn.le
    have hp : 0 ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ n + 1 by omega)
    have hm : 0 ≤ ((n - 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ n - 1 by omega)
    rw [abs_of_nonneg hn', abs_of_nonneg hp, abs_of_nonneg hm, Int.cast_add, Int.cast_sub,
      Int.cast_one, cosh_eq]
    ring_nf
    simp only [exp_sub, exp_neg]
    ring

private theorem eq_zero_of_bounded_angularStencil {a : ℝ} (ha : 0 < a)
    (w : ℤ → ℝ) (hb : BddAbove (range fun n => |w n|))
    (hw : ∀ n : ℤ, (a + 2) * w n = w (n + 1) + w (n - 1)) :
    ∀ n, w n = 0 := by
  let B := sSup (range fun n => |w n|)
  have hB (n : ℤ) : |w n| ≤ B := le_csSup hb ⟨n, rfl⟩
  have hpos : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hlt : (a + 2) * B ≤ 2 * B := by
    rw [← le_div_iff₀' (by linarith : 0 < a + 2)]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨n, rfl⟩
    rw [le_div_iff₀' (by linarith : 0 < a + 2), ← abs_of_pos (by linarith : 0 < a + 2),
      ← abs_mul, hw]
    exact (abs_add_le ..).trans (by linarith only [hB (n + 1), hB (n - 1)])
  have hz : B = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith only [hlt]) ha) hpos
  exact fun n => abs_eq_zero.mp (le_antisymm ((hB n).trans_eq hz) (abs_nonneg _))

/-- The angular transform in one coordinate, with the factor 2π for unnormalized measure. -/
private theorem greenAngularIntegral {a : ℝ} (ha : 0 < a) (c : ℝ) (n : ℤ) :
    (∫ t in Ico (-π) π, cos (c + (n : ℝ) * t) / (a + 2 - 2 * cos t)) =
      2 * π * cos c *
        (exp (-(2 * arsinh (√a / 2)) * |(n : ℝ)|) / (2 * √a * √(1 + a / 4))) := by
  let k := 2 * arsinh (√a / 2)
  have hk : 0 < k := mul_pos (by norm_num) (arsinh_pos_iff.mpr (by positivity))
  have hs : 2 * sinh k = 2 * √a * √(1 + a / 4) := by
    change 2 * sinh (2 * arsinh (√a / 2)) = _
    rw [sinh_two_mul, sinh_arsinh, cosh_arsinh, div_pow, sq_sqrt ha.le]
    norm_num
    ring
  have hcosh : 2 * cosh k = a + 2 := by
    change 2 * cosh (2 * arsinh (√a / 2)) = _
    rw [cosh_two_mul, cosh_arsinh, sinh_arsinh, sq_sqrt (by positivity), div_pow, sq_sqrt ha.le]
    ring
  let M := (2 * π * cos c) / (2 * sinh k)
  let u (n : ℤ) := ∫ t in Ico (-π) π, cos (c + (n : ℝ) * t) / (a + 2 - 2 * cos t)
  let v (n : ℤ) := M * exp (-k * |(n : ℝ)|)
  have hst (z : ℤ) : (a + 2) * v z - v (z + 1) - v (z - 1) =
      if z = 0 then 2 * π * cos c else 0 := by
    change (a + 2) * (M * _) - M * _ - M * _ = _
    rw [← hcosh]
    calc
      _ = M * (2 * cosh k * exp (-k * |(z : ℝ)|) -
          exp (-k * |((z + 1 : ℤ) : ℝ)|) - exp (-k * |((z - 1 : ℤ) : ℝ)|)) := by ring
      _ = _ := by
        rw [expAbsStencil]
        split_ifs
        · exact div_mul_cancel₀ _ (by rw [hs]; positivity)
        · ring
  have hb (z : ℤ) : |u z - v z| ≤ (1 / a) * (2 * π) + |M| := by
    apply (abs_sub_le (u z) 0 (v z)).trans
    rw [sub_zero, zero_sub, abs_neg]
    refine add_le_add ?_ ?_
    · change ‖u z‖ ≤ _
      unfold u
      apply (norm_integral_le_of_norm_le_const (C := 1 / a) ?_).trans
      · simp [measureReal_def, Real.volume_Ico, Real.pi_pos.le, two_mul]
      · filter_upwards with t
        have h : a ≤ a + 2 - 2 * cos t := by linarith [cos_le_one t]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (ha.trans_le h), div_le_div_iff₀ (ha.trans_le h) ha,
          one_mul]
        exact (mul_le_of_le_one_left ha.le (abs_cos_le_one _)).trans h
    · rw [show v z = M * exp (-k * |(z : ℝ)|) from rfl, abs_mul,
        abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (abs_nonneg _)))
  have he := eq_zero_of_bounded_angularStencil ha (fun z => u z - v z)
    ⟨_, by rintro _ ⟨z, rfl⟩; exact hb z⟩ (fun z => by
      have hu := angularStencil a c ha z
      change (a + 2) * u z - u (z + 1) - u (z - 1) = _ at hu
      linarith only [hu, hst z]) n
  change u n = _
  rw [show u n = v n from sub_eq_zero.mp he]
  change ((2 * π * cos c) / (2 * sinh k)) * _ = _
  rw [hs]
  ring

/-- Slice the angular integral in any lattice coordinate. The three remaining coordinates
retain their order under the index embedding that skips the chosen coordinate. -/
public theorem latticeGreen_angular_slice (x : Site) (i : Fin 4) :
    let box : Set (Fin 3 → ℝ) := univ.pi fun _ => Ico (-π) π
    let g (p : Fin 3 → ℝ) :=
      cos (∑ j, p j * (x (i.succAbove j) : ℝ)) *
        (exp (-(2 * arsinh (√(walkDispersion p) / 2)) * |(x i : ℝ)|) /
          (2 * √(walkDispersion p) * √(1 + walkDispersion p / 4)))
    IntegrableOn g box ∧ latticeGreen x = ((2 * π) ^ 3)⁻¹ * ∫ p in box, g p := by
  let I := Ico (-π) π
  let B₃ : Set (Fin 3 → ℝ) := univ.pi fun _ => I
  let B₄ : Set (Fin 4 → ℝ) := univ.pi fun _ => I
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Fin 3 → ℝ) := volume.restrict B₃
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i
  have hm : MeasurePreserving e (volume.restrict B₄) (μ.prod ν) := by
    change MeasurePreserving e ((Measure.pi fun _ : Fin 4 => volume).restrict B₄)
      (μ.prod ((Measure.pi fun _ : Fin 3 => volume).restrict B₃))
    rw [show B₄ = univ.pi (fun _ => I) from rfl, show B₃ = univ.pi (fun _ => I) from rfl,
      Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    exact measurePreserving_piFinSuccAbove (fun _ => μ) i
  let f (p : Fin 4 → ℝ) := cos (∑ j, p j * (x j : ℝ)) / walkDispersion p
  let F (z : ℝ × (Fin 3 → ℝ)) := f (e.symm z)
  have hi : IntegrableOn f B₄ := walk_integrable_green_integrand x
  have hF : Integrable F (μ.prod ν) :=
    ((hm.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hphase (t : ℝ) (p : Fin 3 → ℝ) :
      (∑ j, e.symm (t, p) j * (x j : ℝ)) =
        (∑ j, p j * (x (i.succAbove j) : ℝ)) + (x i : ℝ) * t := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, i.insertNth_apply_same,
      i.insertNth_apply_succAbove]
    ring
  have hs (t : ℝ) (p : Fin 3 → ℝ) :
      walkDispersion (e.symm (t, p)) = walkDispersion p + 2 - 2 * cos t := by
    rw [walkDispersion_eq_sum_cos, walkDispersion_eq_sum_cos, Fin.sum_univ_succAbove _ i]
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, i.insertNth_apply_same,
      i.insertNth_apply_succAbove]
    ring
  let g (p : Fin 3 → ℝ) :=
    cos (∑ j, p j * (x (i.succAbove j) : ℝ)) *
      (exp (-(2 * arsinh (√(walkDispersion p) / 2)) * |(x i : ℝ)|) /
        (2 * √(walkDispersion p) * √(1 + walkDispersion p / 4)))
  have heq : (fun p => ∫ t, F (t, p) ∂μ) =ᵐ[ν] fun p => (2 * π) * g p := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      ae_restrict_of_ae (Measure.ae_ne volume (0 : Fin 3 → ℝ))] with p hp hp₀
    have ha := walkDispersion_pos p
      (fun j => abs_le.mpr ⟨(mem_univ_pi.mp hp j).1, (mem_univ_pi.mp hp j).2.le⟩) hp₀
    simpa only [F, f, hphase, hs, μ, g, mul_assoc] using
      greenAngularIntegral ha (∑ j, p j * (x (i.succAbove j) : ℝ)) (x i)
  have hg := hF.integral_prod_right.congr heq
  change IntegrableOn g B₃ ∧ _
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)) g).mp hg, ?_⟩
  rw [latticeGreen_angular_inversion]
  change ((2 * π) ^ 4)⁻¹ * (∫ p, f p ∂volume.restrict B₄) =
    ((2 * π) ^ 3)⁻¹ * ∫ p, g p ∂ν
  rw [← (hm.symm e).integral_comp e.symm.measurableEmbedding f]
  change ((2 * π) ^ 4)⁻¹ * (∫ z, F z ∂μ.prod ν) = _
  rw [integral_prod_symm _ hF, integral_congr_ae heq, integral_const_mul]
  field_simp [Real.pi_ne_zero]

end Phi44.Proofs
