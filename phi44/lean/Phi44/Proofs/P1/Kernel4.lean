module

public import Phi44.Statements.Foundations.P1.Block
public import Phi44.Statements.Foundations.P1b.Dynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-! # The four-dimensional Green kernel

The kernel and cube are those of line 155. Local integrability and the fourth-power
bound use the dimension and decay in line 3791. The same local estimate
controls the free-field covariance of line 206.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs

namespace Kernel4

private theorem inverseSquare_ball_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 4) (R : ℝ) :
    IntegrableOn (fun z : E => (‖z‖ ^ 2)⁻¹) (Metric.ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
    (by rw [hd]; norm_num) (by rw [hd]; norm_num) ?_ (by fun_prop)
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg z),
    Real.rpow_two, one_mul]

private abbrev Point := Fin 4 → ℝ

private def kernel (z : Point) : ℝ := (4 * Real.pi ^ 2 * euclidNorm z ^ 2)⁻¹

private theorem kernel_sub_comm (x y : Point) : kernel (x - y) = kernel (y - x) := by
  have h (i : Fin 4) : (x - y) i ^ 2 = (y - x) i ^ 2 := by
    change (x i - y i) ^ 2 = (y i - x i) ^ 2
    ring
  simp only [kernel, euclidNorm, h]

private def profile (x : Point) : ℝ := ∫ y in unitCube, kernel (x - y)

private theorem norm_sq_le (z : Point) : ‖z‖ ^ 2 ≤ euclidNorm z ^ 2 := by
  have hsum : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [euclidNorm, Real.sq_sqrt hsum]
  have h := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (∑ i, z i ^ 2))).2
    (fun i => by
      rw [Real.norm_eq_abs]
      calc
        |z i| = Real.sqrt (z i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (z j))
          (Finset.mem_univ i)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hsum)

private theorem kernel_nonneg (z : Point) : 0 ≤ kernel z := by
  unfold kernel
  positivity

private theorem kernel_pos {z : Point} (hz : z ≠ 0) : 0 < kernel z := by
  have h : 0 < euclidNorm z ^ 2 :=
    (pow_pos (norm_pos_iff.mpr hz) 2).trans_le (norm_sq_le z)
  unfold kernel
  positivity

private theorem kernel_measurable : Measurable kernel := by
  unfold kernel euclidNorm
  fun_prop

private theorem kernel_bound (z : Point) :
    kernel z ≤ (4 * Real.pi ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹ := by
  by_cases hz : z = 0
  · subst z
    simp [kernel, euclidNorm]
  rw [kernel, mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (norm_pos_iff.mpr hz) 2)
    (norm_sq_le z)) (by positivity)

private theorem dim_point : Module.finrank ℝ Point = 4 := by
  simp [Point]

private theorem kernel_ball_integrable (R : ℝ) :
    IntegrableOn kernel (Metric.ball (0 : Point) R) := by
  refine ((inverseSquare_ball_integrable dim_point R).const_mul
    (4 * Real.pi ^ 2)⁻¹).mono' kernel_measurable.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg z)]
    exact kernel_bound z

private theorem cube_norm_le {y : Point} (hy : y ∈ unitCube) : ‖y‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hy.1 i, hy.2 i⟩

private theorem cube_measurable : MeasurableSet unitCube :=
  measurableSet_Icc

private theorem cube_volume : volume unitCube = 1 := by
  rw [unitCube, Real.volume_Icc_pi]
  norm_num

private theorem profile_integrand_integrable (x : Point) :
    IntegrableOn (fun y => kernel (x - y)) unitCube := by
  simp_rw [kernel_sub_comm x]
  let s := Metric.ball (0 : Point) (‖x‖ + 1)
  have hs : unitCube ⊆ (fun y => y - x) ⁻¹' s := by
    intro y hy
    change y - x ∈ Metric.ball 0 (‖x‖ + 1)
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [norm_sub_le y x, cube_norm_le hy]
  have he : MeasurableEmbedding (fun y : Point => y - x) :=
    (MeasurableEquiv.subRight x).measurableEmbedding
  exact ((measurePreserving_add_right (volume : Measure Point) (-x)).integrableOn_comp_preimage he).2
    (kernel_ball_integrable (‖x‖ + 1)) |>.mono_set hs

private theorem profile_measurable : StronglyMeasurable profile := by
  have h : Measurable (fun p : Point × Point => kernel (p.1 - p.2)) :=
    kernel_measurable.comp (measurable_fst.sub measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'

private theorem profile_nonneg (x : Point) : 0 ≤ profile x :=
  integral_nonneg fun _ => kernel_nonneg _

private theorem profile_pos (x : Point) : 0 < profile x := by
  unfold profile
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ =>
    kernel_nonneg _) (profile_integrand_integrable x)]
  have he : Function.support (fun y => kernel (x - y)) ∩ unitCube = unitCube \ {x} := by
    ext y
    constructor
    · rintro ⟨hy, hc⟩
      refine ⟨hc, ?_⟩
      rintro rfl
      simp [kernel, euclidNorm, Function.mem_support] at hy
    · rintro ⟨hc, hy⟩
      exact ⟨(kernel_pos (sub_ne_zero.mpr (Ne.symm hy))).ne', hc⟩
  rw [he, measure_sdiff_null (measure_singleton x), cube_volume]
  exact zero_lt_one

private theorem profile_near {x : Point} (hx : ‖x‖ ≤ 1) :
    profile x ≤ ∫ z in Metric.ball (0 : Point) 2, kernel z := by
  let s := Metric.ball (0 : Point) 2
  let f := s.indicator kernel
  have hf : Integrable f :=
    (integrable_indicator_iff measurableSet_ball).2 (kernel_ball_integrable 2)
  have hp : MeasurePreserving (fun y : Point => y - x) volume volume :=
    measurePreserving_add_right (volume : Measure Point) (-x)
  have he : MeasurableEmbedding (fun y : Point => y - x) :=
    (MeasurableEquiv.subRight x).measurableEmbedding
  calc
    profile x = ∫ y in unitCube, f (y - x) := by
      apply setIntegral_congr_fun cube_measurable
      intro y hy
      have hxy : y - x ∈ s := by
        change y - x ∈ Metric.ball 0 2
        rw [Metric.mem_ball, dist_zero_right]
        linarith only [norm_sub_le y x, hx, cube_norm_le hy]
      change kernel (x - y) = s.indicator kernel (y - x)
      rw [kernel_sub_comm x, indicator_of_mem hxy]
    _ ≤ ∫ y, f (y - x) :=
      setIntegral_le_integral (hp.integrable_comp_emb he |>.2 hf)
        (Filter.Eventually.of_forall fun y => indicator_nonneg (fun z _ => kernel_nonneg z) _)
    _ = ∫ z in s, kernel z := by
      rw [hp.integral_comp he]
      exact integral_indicator measurableSet_ball

private theorem profile_far {x : Point} (hx : 1 < ‖x‖) :
    profile x ≤ (4 * Real.pi ^ 2)⁻¹ * 16 * ((1 + ‖x‖) ^ 2)⁻¹ := by
  let C := (4 * Real.pi ^ 2)⁻¹ * 16 * ((1 + ‖x‖) ^ 2)⁻¹
  have hpt : ∀ y ∈ unitCube, kernel (x - y) ≤ C := by
    intro y hy
    have hxy : (1 + ‖x‖) / 4 ≤ ‖x - y‖ := by
      have h := norm_add_le (x - y) y
      rw [sub_add_cancel] at h
      linarith only [h, hx, cube_norm_le hy]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + ‖x‖) / 4) hxy 2
    have h := inv_anti₀ (by positivity : 0 < ((1 + ‖x‖) / 4) ^ 2) hpow
    apply (kernel_bound (x - y)).trans
    unfold C
    rw [div_pow, inv_div] at h
    norm_num at h
    simpa only [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_left h (show 0 ≤ (4 * Real.pi ^ 2)⁻¹ by positivity)
  calc
    profile x ≤ ∫ _ in unitCube, C :=
      setIntegral_mono_on (profile_integrand_integrable x)
        (integrableOn_const (by rw [cube_volume]; exact ENNReal.one_lt_top.ne))
        cube_measurable hpt
    _ = C := by rw [setIntegral_const, measureReal_def, cube_volume, ENNReal.toReal_one, one_smul]

private theorem profile_decay :
    ∃ C > (0 : ℝ), ∀ x : Point, profile x ≤ C * ((1 + ‖x‖) ^ 2)⁻¹ := by
  let A := ∫ z in Metric.ball (0 : Point) 2, kernel z
  have hA : 0 ≤ A := integral_nonneg fun _ => kernel_nonneg _
  let B := (4 * Real.pi ^ 2)⁻¹ * 16
  have hB : 0 < B := by unfold B; positivity
  refine ⟨4 * A + B, by linarith only [hA, hB], fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have hs : (1 + ‖x‖) ^ 2 ≤ 4 := by
      nlinarith only [norm_nonneg x, hx, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]
    apply (profile_near hx).trans
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs hA, hB]
  · exact (profile_far (lt_of_not_ge hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity))

private theorem profile_fourth_integrable : Integrable (fun x => profile x ^ 4) := by
  obtain ⟨C, _, h⟩ := profile_decay
  have hi := (integrable_one_add_norm (μ := (volume : Measure Point)) (r := 8)
    (by rw [dim_point]; norm_num)).const_mul (C ^ 4)
  refine hi.mono' (profile_measurable.measurable.pow_const 4).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (profile_nonneg x) 4)]
  refine (pow_le_pow_left₀ (profile_nonneg x) (h x) 4).trans_eq ?_
  rw [mul_pow, inv_pow, ← pow_mul, Real.rpow_neg (by positivity),
    ← Real.rpow_natCast]
  norm_num

end Kernel4

open Kernel4

/-- The inner and outer integrals in line 155 exist, and the outer integral is positive. -/
public theorem blockIntegralWellDefined : BlockIntegralWellDefined.Stmt := by
  refine ⟨profile_integrand_integrable, profile_fourth_integrable, ?_⟩
  change 0 < ∫ x, profile x ^ 4
  rw [integral_pos_iff_support_of_nonneg (fun x => pow_nonneg (profile_nonneg x) 4)
    profile_fourth_integrable]
  have h : Function.support (fun x => profile x ^ 4) = univ :=
    eq_univ_of_forall fun x => (pow_pos (profile_pos x) 4).ne'
  rw [h]
  exact (measure_mono (subset_univ unitCube)).trans_lt' (by rw [cube_volume]; exact zero_lt_one)

namespace Kernel4

private def nearInverseSquare : Space → ℝ :=
  (Metric.ball 0 1).indicator (fun z => (‖z‖ ^ 2)⁻¹)

private theorem nearInverseSquare_integrable : Integrable nearInverseSquare :=
  (integrable_indicator_iff measurableSet_ball).2
    (inverseSquare_ball_integrable finrank_euclideanSpace_fin 1)

private theorem nearInverseSquare_nonneg (z : Space) : 0 ≤ nearInverseSquare z :=
  indicator_nonneg (fun _ _ => by positivity) z

private theorem covarianceProfile_bound (h : SchwartzTestFn) :
    ∃ C ≥ (0 : ℝ), ∀ x : Space,
      Integrable (fun y : Space => h y * (‖x - y‖ ^ 2)⁻¹) ∧
        ‖∫ y : Space, h y * (‖x - y‖ ^ 2)⁻¹‖ ≤ C := by
  let M := (SchwartzMap.seminorm ℝ 0 0) h
  have hM : ∀ y, ‖h y‖ ≤ M := h.norm_le_seminorm ℝ
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let C := M * (∫ z, nearInverseSquare z) + ∫ y, ‖h y‖
  refine ⟨C, add_nonneg (mul_nonneg hM₀ (integral_nonneg nearInverseSquare_nonneg))
    (integral_nonneg (fun y => norm_nonneg (h y))), fun x => ?_⟩
  have hp : MeasurePreserving (fun y : Space => y - x) volume volume :=
    measurePreserving_add_right (volume : Measure Space) (-x)
  have he : MeasurableEmbedding (fun y : Space => y - x) :=
    (MeasurableEquiv.subRight x).measurableEmbedding
  have hnear : Integrable (fun y : Space => nearInverseSquare (y - x)) :=
    (hp.integrable_comp_emb he).2 nearInverseSquare_integrable
  have hmajor : Integrable (fun y : Space => M * nearInverseSquare (y - x) + ‖h y‖) :=
    (hnear.const_mul M).add h.integrable.norm
  have hbound : ∀ y : Space,
      ‖h y * (‖x - y‖ ^ 2)⁻¹‖ ≤ M * nearInverseSquare (y - x) + ‖h y‖ := by
    intro y
    rw [norm_mul, Real.norm_eq_abs ((‖x - y‖ ^ 2)⁻¹), abs_of_nonneg (by positivity),
      norm_sub_rev x y]
    by_cases hy : y - x ∈ Metric.ball (0 : Space) 1
    · rw [nearInverseSquare, indicator_of_mem hy]
      exact (mul_le_mul_of_nonneg_right (hM y) (by positivity)).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · rw [nearInverseSquare, indicator_of_notMem hy, mul_zero, zero_add]
      have hdist : 1 ≤ ‖y - x‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hy
      have hinv : (‖y - x‖ ^ 2)⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀
        exact one_le_pow₀ hdist
      exact mul_le_of_le_one_right (norm_nonneg _) hinv
  have hmeas : AEStronglyMeasurable (fun y : Space => h y * (‖x - y‖ ^ 2)⁻¹) volume := by
    fun_prop
  refine ⟨hmajor.mono' hmeas (Filter.Eventually.of_forall hbound), ?_⟩
  refine (norm_integral_le_of_norm_le hmajor (Filter.Eventually.of_forall hbound)).trans_eq ?_
  rw [integral_add (hnear.const_mul M) h.integrable.norm, integral_const_mul,
    hp.integral_comp he nearInverseSquare]

end Kernel4

/-- Both integrations against the Green kernel defining the covariance at line 206 converge. -/
public theorem freeFieldCovarianceIntegrable : FreeFieldCovarianceIntegrable.Stmt := by
  intro f h
  obtain ⟨C, _, hprofile⟩ := covarianceProfile_bound h
  let a := (4 * Real.pi ^ 2)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hfactor (x y : Space) :
      f x * h y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2) =
        (a * f x) * (h y * (‖x - y‖ ^ 2)⁻¹) := by
    rw [div_eq_mul_inv, mul_inv]
    unfold a
    ring
  refine ⟨fun x => ?_, ?_⟩
  · simp_rw [hfactor x]
    exact ((hprofile x).1.const_mul (a * f x))
  have hm : Measurable (fun p : Space × Space =>
      f p.1 * h p.2 / (4 * Real.pi ^ 2 * ‖p.1 - p.2‖ ^ 2)) := by
    fun_prop
  refine (f.integrable.norm.const_mul (a * C)).mono'
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp_rw [hfactor x, integral_const_mul]
  rw [norm_mul, norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha]
  calc
    a * ‖f x‖ * ‖∫ y : Space, h y * (‖x - y‖ ^ 2)⁻¹‖ ≤ a * ‖f x‖ * C :=
      mul_le_mul_of_nonneg_left (hprofile x).2 (mul_nonneg ha (norm_nonneg _))
    _ = a * C * ‖f x‖ := mul_right_comm _ _ _

end Phi44.Proofs
