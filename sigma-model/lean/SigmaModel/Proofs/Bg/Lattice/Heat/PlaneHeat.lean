module

public import SigmaModel.Statements.Bg.Lattice.PlaneHeat
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The planar heat semigroup

Proof of `PlaneHeat.Stmt` for the heat flow of L496–L504 and the smoothing estimate
used at L8266.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution

namespace SigmaModel.Bg

namespace Heat

local notation "E" => Amb 2
local notation "K" => planeHeatKernel
local notation "S" => planeHeat

theorem kernel_space_continuous (t : ℝ) : Continuous (K t) := by
  unfold planeHeatKernel
  fun_prop

theorem kernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : E) : 0 ≤ K t x := by
  unfold planeHeatKernel
  positivity

theorem kernel_bound {t : ℝ} (ht : 0 < t) (x : E) : K t x ≤ (4 * Real.pi * t)⁻¹ := by
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private theorem integral_gaussian_plane {b : ℝ} (hb : 0 < b) :
    (∫ x : E, Real.exp (-b * ‖x‖ ^ 2)) = Real.pi / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  norm_num [finrank_euclideanSpace_fin]

theorem kernel_integral {t : ℝ} (ht : 0 < t) : (∫ x : E, K t x) = 1 := by
  unfold planeHeatKernel
  rw [integral_const_mul]
  simp_rw [show ∀ x : E, -‖x‖ ^ 2 / (4 * t) = -(4 * t)⁻¹ * ‖x‖ ^ 2 from
    fun x => by ring]
  rw [integral_gaussian_plane (by positivity), div_inv_eq_mul]
  rw [show Real.pi * (4 * t) = 4 * Real.pi * t by ring]
  exact inv_mul_cancel₀ (by positivity)

theorem kernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (K t) :=
  Integrable.of_integral_ne_zero (by rw [kernel_integral ht]; exact one_ne_zero)

local notation:70 f:70 " ⋆ₘ " g:71 => convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

theorem apply_pos {t : ℝ} (ht : 0 < t) (f : E → ℝ) (x : E) :
    S t f x = ∫ y, K t (x - y) * f y := ite_eq_left ht

theorem apply_nonpos {t : ℝ} (ht : t ≤ 0) (f : E → ℝ) :
    S t f = f := funext fun _ => ite_eq_right (not_lt.mpr ht)

private theorem heat_eq_conv {t : ℝ} (ht : 0 < t) (f : E → ℝ) :
    S t f = f ⋆ₘ K t := by
  ext x
  simp only [apply_pos ht, convolution_mul, mul_comm]

theorem bounded_integrand {k f : E → ℝ} {B : ℝ}
    (hk : Continuous k) (hb : ∀ x, |k x| ≤ B) (hf : Integrable f) (x : E) :
    Integrable (fun y => k (x - y) * f y) := by
  apply (hf.abs.const_mul B).mono'
  · exact (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

theorem heat_integrand {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hf : Integrable f) (x : E) : Integrable (fun y => K t (x - y) * f y) :=
  bounded_integrand (kernel_space_continuous t)
    (fun y => (abs_of_nonneg (kernel_nonneg ht.le y)).trans_le (kernel_bound ht y)) hf x

private theorem gaussian_exponent {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (x y : E) :
    -‖y‖ ^ 2 / (4 * t) + -‖x - y‖ ^ 2 / (4 * v) =
      -‖x‖ ^ 2 / (4 * (t + v)) +
        -‖y - (t / (t + v)) • x‖ ^ 2 / (4 * (t * v / (t + v))) := by
  have hsum : 0 < t + v := add_pos ht hv
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

private theorem gaussian_product {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (x y : E) :
    K t y * K v (x - y) =
      K (t + v) x * K (t * v / (t + v)) (y - (t / (t + v)) • x) := by
  have hsum : 0 < t + v := add_pos ht hv
  have hp := Real.pi_pos
  unfold planeHeatKernel
  have hc : (4 * Real.pi * t)⁻¹ * (4 * Real.pi * v)⁻¹ =
      (4 * Real.pi * (t + v))⁻¹ * (4 * Real.pi * (t * v / (t + v)))⁻¹ := by
    field_simp
  rw [mul_mul_mul_comm, ← Real.exp_add, gaussian_exponent ht hv, Real.exp_add, hc]
  ac_rfl

theorem kernel_convolution {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    K t ⋆ₘ K v = K (t + v) := by
  ext x
  rw [convolution_mul]
  simp_rw [gaussian_product ht hv]
  rw [integral_const_mul, integral_sub_right_eq_self, kernel_integral (by positivity), mul_one]

theorem semigroup {f : E → ℝ} (hf : Integrable f) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    S t (S v f) = S (t + v) f := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [apply_nonpos le_rfl, zero_add]
  rcases hv.eq_or_lt with rfl | hv
  · rw [apply_nonpos le_rfl, add_zero]
  rw [heat_eq_conv ht, heat_eq_conv hv, heat_eq_conv (add_pos ht hv),
    ← add_comm v t, ← kernel_convolution hv ht]
  ext x
  apply convolution_assoc (hL := fun (a b c : ℝ) => mul_assoc a b c)
  · exact hf.aestronglyMeasurable
  · exact (kernel_space_continuous v).aestronglyMeasurable
  · exact (kernel_space_continuous t).aestronglyMeasurable
  · exact hf.ae_convolution_exists _ (kernel_integrable hv)
  · exact (kernel_integrable hv).norm.ae_convolution_exists _ (kernel_integrable ht).norm
  · simp only [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hv.le _),
      abs_of_nonneg (kernel_nonneg ht.le _)]
    rw [kernel_convolution hv ht]
    exact (heat_integrand (add_pos hv ht) hf.abs x).congr
      (Filter.Eventually.of_forall fun y => mul_comm _ _)

theorem convolution_l1 {k f : E → ℝ} (hi : Integrable k) (hf : Integrable f) :
    Integrable (f ⋆ₘ k) ∧
      (∫ x, |(f ⋆ₘ k) x|) ≤ (∫ x, |f x|) * (∫ x, |k x|) := by
  have h := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hi
  refine ⟨h.integral_prod_left, ?_⟩
  calc
    (∫ x, |(f ⋆ₘ k) x|) ≤ ∫ x, ( (fun y => |f y|) ⋆ₘ fun y => |k y|) x := by
      apply integral_mono h.integral_prod_left.abs
        (hf.abs.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hi.abs).integral_prod_left
      intro x
      change |∫ y, f y * k (x - y)| ≤ ∫ y, |f y| * |k (x - y)|
      simpa only [abs_mul] using
        (abs_integral_le_integral_abs (f := fun y => f y * k (x - y)))
    _ = _ := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.abs hi.abs

theorem heat_l1 {f : E → ℝ} (hf : Integrable f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (S t f) ∧ (∫ x, S t f x) = (∫ x, f x) ∧
      (∫ x, |S t f x|) ≤ ∫ x, |f x| := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [apply_nonpos le_rfl]
    exact ⟨hf, rfl, le_rfl⟩
  rw [heat_eq_conv ht]
  have h := convolution_l1 (kernel_integrable ht) hf
  have hnorm : (∫ x, |K t x|) = 1 := by
    simp_rw [abs_of_nonneg (kernel_nonneg ht.le _), kernel_integral ht]
  refine ⟨h.1, ?_, h.2.trans_eq (by rw [hnorm, mul_one])⟩
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf (kernel_integrable ht)]
  change (∫ x, f x) * (∫ x, K t x) = _
  rw [kernel_integral ht, mul_one]

private theorem heat_bound {f : E → ℝ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) (x : E) :
    |S t f x| ≤ (4 * Real.pi * t)⁻¹ * ∫ y, |f y| := by
  rw [apply_pos ht, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (heat_integrand ht hf x).abs (hf.abs.const_mul _) fun y => ?_)
  rw [abs_mul, abs_of_nonneg (kernel_nonneg ht.le _)]
  exact mul_le_mul_of_nonneg_right (kernel_bound ht _) (abs_nonneg _)

theorem heat_smoothing {f : E → ℝ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    MemLp (S t f) 2 volume ∧
      planeL2 (S t f) ≤ Real.sqrt ((4 * Real.pi)⁻¹) * (∫ x, |f x|) / Real.sqrt t := by
  let A := ∫ x, |f x|
  let B := (4 * Real.pi * t)⁻¹ * A
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hi := (heat_l1 hf ht.le).1
  have hs (x : E) : |S t f x| ^ 2 ≤ B * |S t f x| := by
    simpa only [pow_two] using
      mul_le_mul_of_nonneg_right (heat_bound hf ht x) (abs_nonneg (S t f x))
  have hsq : Integrable (fun x => |S t f x| ^ 2) := by
    have hm : AEStronglyMeasurable (fun x => S t f x ^ 2) volume :=
      hi.aestronglyMeasurable.pow 2
    refine (hi.abs.const_mul B).mono' (by simpa only [sq_abs] using hm) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs x
  refine ⟨(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    (by simpa only [sq_abs] using hsq), ?_⟩
  have hcap : (∫ x, |S t f x| ^ 2) ≤ B * A := by
    calc
      _ ≤ ∫ x, B * |S t f x| := integral_mono hsq (hi.abs.const_mul B) hs
      _ ≤ B * A := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (heat_l1 hf ht.le).2.2 hB
  refine (Real.sqrt_le_sqrt hcap).trans_eq ?_
  change Real.sqrt ((4 * Real.pi * t)⁻¹ * A * A) = _
  rw [mul_assoc, ← sq, Real.sqrt_mul (by positivity), Real.sqrt_sq hA,
    Real.sqrt_inv, Real.sqrt_mul (by positivity), div_eq_mul_inv, mul_inv_rev]
  change _ = Real.sqrt (4 * Real.pi)⁻¹ * A * (Real.sqrt t)⁻¹
  rw [Real.sqrt_inv]
  ring

private theorem sq_heat_le {f : E → ℝ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    {t : ℝ} (ht : 0 < t) (x : E) : (S t f x) ^ 2 ≤ S t (fun y => f y ^ 2) x := by
  let a := S t f x
  have hk := (kernel_integrable ht).comp_sub_left x
  have h₀ := heat_integrand ht hf x
  have h₂ := heat_integrand ht hf₂.integrable_sq x
  have hnorm : (∫ y : E, K t (x - y)) = 1 :=
    (integral_sub_left_eq_self (K t) volume x).trans (kernel_integral ht)
  have hnonneg : 0 ≤ ∫ y : E,
      K t (x - y) * f y ^ 2 - (2 * a) * (K t (x - y) * f y) +
        a ^ 2 * K t (x - y) := by
    apply integral_nonneg
    intro y
    convert mul_nonneg (kernel_nonneg ht.le (x - y)) (sq_nonneg (f y - a)) using 1
    ring
  have hfirst : Integrable
      (fun y => K t (x - y) * f y ^ 2 - (2 * a) * (K t (x - y) * f y)) :=
    h₂.sub (h₀.const_mul (2 * a))
  rw [integral_add hfirst (hk.const_mul (a ^ 2)),
    integral_sub h₂ (h₀.const_mul (2 * a)), integral_const_mul, integral_const_mul, hnorm,
    ← apply_pos ht, ← apply_pos ht] at hnonneg
  change 0 ≤ S t (fun y => f y ^ 2) x - (2 * a) * a + a ^ 2 * 1 at hnonneg
  nlinarith only [hnonneg]

theorem heat_l2 {f : E → ℝ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (S t f) 2 volume ∧ (∫ x, S t f x ^ 2) ≤ ∫ x, f x ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [apply_nonpos le_rfl]
    exact ⟨hf₂, le_rfl⟩
  have hm := (heat_smoothing hf ht).1
  refine ⟨hm, ?_⟩
  have h := heat_l1 hf₂.integrable_sq ht.le
  exact (integral_mono hm.integrable_sq h.1 (sq_heat_le hf hf₂ ht)).trans_eq h.2.1

theorem heat_l2_contract {f : E → ℝ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (S t f) 2 volume ∧ planeL2 (S t f) ≤ planeL2 f := by
  have h := heat_l2 hf hf₂ ht
  exact ⟨h.1, Real.sqrt_le_sqrt (by simpa only [sq_abs] using h.2)⟩

theorem heat_sub_smul {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g) (a t : ℝ) :
    S t (fun y => f y - a * g y) = fun x => S t f x - a * S t g x := by
  by_cases ht : 0 < t
  · ext x
    simp only [apply_pos ht]
    calc
      _ = ∫ y, K t (x - y) * f y - a * (K t (x - y) * g y) := by
        congr 1
        ext y
        ring
      _ = _ := by
        rw [integral_sub (heat_integrand ht hf x) ((heat_integrand ht hg x).const_mul a),
          integral_const_mul]
  · simp only [apply_nonpos (le_of_not_gt ht)]

theorem heat_symmetric {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, g x * S t f x) = ∫ x, f x * S t g x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [apply_nonpos le_rfl, mul_comm]
  have hc : Continuous fun z : E × E => K t (z.1 - z.2) :=
    (kernel_space_continuous t).comp (continuous_fst.sub continuous_snd)
  have hi : Integrable (fun z : E × E => g z.1 * (K t (z.1 - z.2) * f z.2))
      (volume.prod volume) := by
    refine ((hg.abs.mul_prod hf.abs).const_mul (4 * Real.pi * t)⁻¹).mono' ?_ ?_
    · exact hg.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    · exact Filter.Eventually.of_forall fun z => by
        change ‖g z.1 * (K t (z.1 - z.2) * f z.2)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (kernel_nonneg ht.le _)]
        calc
          _ ≤ |g z.1| * ((4 * Real.pi * t)⁻¹ * |f z.2|) := by
            gcongr
            exact kernel_bound ht _
          _ = _ := by ring
  simp_rw [apply_pos ht, ← integral_const_mul]
  rw [integral_integral_swap (f := fun x y => g x * (K t (x - y) * f y)) hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => integral_congr_ae
    (Filter.Eventually.of_forall fun x => by
      have he : K t (x - y) = K t (y - x) := by
        unfold planeHeatKernel
        rw [norm_sub_rev]
      change g x * (K t (x - y) * f y) = f y * (K t (y - x) * g x)
      rw [he]
      ring)

theorem planeL2_sq {f : E → ℝ} : planeL2 f ^ 2 = ∫ x, f x ^ 2 := by
  unfold planeL2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp only [sq_abs]

end Heat

theorem PlaneHeat.proof : PlaneHeat.Stmt := by
  refine ⟨Real.sqrt ((4 * Real.pi)⁻¹), by positivity, fun f hf => ?_⟩
  exact ⟨fun _ ht => Heat.heat_integrand ht hf, fun _ => Heat.heat_l1 hf,
    fun _ _ => Heat.semigroup hf, fun _ => Heat.heat_smoothing hf,
    fun hf₂ _ => Heat.heat_l2_contract hf hf₂⟩

end SigmaModel.Bg
