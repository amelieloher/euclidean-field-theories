module

public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Mixture
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The kernel of `K_s⁻¹ D_{s,R}`

Paper `paper/phi44eps.tex`, proof of Lemma 17.7 (lines 7327–7331). The window is the mixture `D_{s,R} = c ∫_{s²}^{R²} p_t t^{-1-α/2} dt` of heat kernels, so `D_{s,R} = K_s 𝓛` with the nonnegative kernel
`𝓛 = c ∫_{s²}^{R²} p_{t-s²} t^{-1-α/2} dt` (`layerKernel`, `heat_mul_layer`), and `∑ₓ 𝓛(x) e^{a|x|} ≤ C d_s` for `aR ≤ 1` (`sum_layer_le`).
-/

public section

open Finset MeasureTheory Set
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.LongLengths

open MobilityBounds TestVector

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The kernel of `K_s⁻¹ D_{s,R}`. -/
noncomputable def layerKernel (ε s R : ℝ) : TorusField N := fun x => subordConst ε * ∫ t in Ioc (s ^ 2) (R ^ 2), torusHeatKernel N (t - s ^ 2) x * t ^ (-1 - alphaExp ε / 2)

private theorem continuous_torusHeat (x : TorusSite N) : Continuous fun t => torusHeatKernel N t x := by
  unfold torusHeatKernel torusLaplaceKernel
  fun_prop

private theorem torusHeat_le_one {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) : torusHeatKernel N t x ≤ 1 := by
  rw [← Kernels.sum_torusHeatKernel N t]
  exact single_le_sum (f := fun y => torusHeatKernel N t y) (fun y _ => Kernels.torusHeatKernel_nonneg N ht y) (Finset.mem_univ x)

private theorem integrableOn_heat {ε r u : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hu : u ≤ r ^ 2) (x : TorusSite N) :
    IntegrableOn (fun t => torusHeatKernel N (t - u) x * t ^ (-1 - alphaExp ε / 2)) (Ioi (r ^ 2)) := by
  have hr2 : 0 < r ^ 2 := by positivity
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by rw [alphaExp]; linarith) hr2)
    (((continuous_torusHeat x).measurable.comp (measurable_id.sub_const u)).mul (by fun_prop)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht1 : r ^ 2 < t := ht
  have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg (hr2.trans ht1).le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_of_nonneg (Kernels.torusHeatKernel_nonneg N (by linarith) x)]
  exact mul_le_of_le_one_left hp (torusHeat_le_one (by linarith) x)

private theorem window_eq {ε r R : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hrR : r ≤ R) (x : TorusSite N) :
    torusWindowKernel N ε r (.ofReal R) x = subordConst ε * ∫ t in Ioc (r ^ 2) (R ^ 2), torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2) := by
  have hle : r ^ 2 ≤ R ^ 2 := by gcongr
  have hi : IntegrableOn (fun t => torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2)) (Ioi (r ^ 2)) := by
    simpa only [sub_zero] using integrableOn_heat (ε := ε) hε hr (sq_nonneg r) x
  have h := setIntegral_union (Ioc_disjoint_Ioi_same (a := r ^ 2) (b := R ^ 2)) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hle))
  rw [Ioc_union_Ioi_eq_Ioi hle] at h
  rw [torusWindowKernel_ofReal N ε r (hr.trans_le hrR), torusCutKernel, torusCutKernel, h]
  ring

private theorem subordConst_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : 0 ≤ subordConst ε := by
  have h1 : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith)
  have h2 : 0 ≤ alphaExp ε / 2 := by rw [alphaExp]; linarith
  exact div_nonneg h2 h1.le

theorem layerKernel_nonneg {ε s R : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (x : TorusSite N) : 0 ≤ layerKernel N ε s R x := by
  refine mul_nonneg (subordConst_nonneg hε hε1) (setIntegral_nonneg measurableSet_Ioc fun t ht => ?_)
  exact mul_nonneg (Kernels.torusHeatKernel_nonneg N (by linarith [ht.1]) x) (Real.rpow_nonneg ((sq_nonneg s).trans ht.1.le) _)

/-- `K_s 𝓛 = D_{s,R}`. -/
theorem heat_mul_layer {ε s R : ℝ} (hε : 0 ≤ ε) (hs : 0 < s) (hsR : s ≤ R) : heat N (s ^ 2) * Matrix.circulant (layerKernel N ε s R) = torusWindowMatrix N ε s (.ofReal R) := by
  ext x y
  rw [torusWindowMatrix, window_eq hε hs hsR, Matrix.mul_apply]
  have hi (z : TorusSite N) := ((integrableOn_heat (ε := ε) hε hs le_rfl (z - y)).mono_set (Ioc_subset_Ioi_self : Ioc (s ^ 2) (R ^ 2) ⊆ _)).const_mul (heat N (s ^ 2) x z)
  have e (z : TorusSite N) : heat N (s ^ 2) x z * Matrix.circulant (layerKernel N ε s R) z y =
      subordConst ε * ∫ t in Ioc (s ^ 2) (R ^ 2), heat N (s ^ 2) x z * (torusHeatKernel N (t - s ^ 2) (z - y) * t ^ (-1 - alphaExp ε / 2)) := by
    rw [Matrix.circulant_apply, layerKernel, integral_const_mul]
    ring
  simp only [e]
  rw [← mul_sum, ← integral_finsetSum _ fun z _ => hi z]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have h1 := congrFun (congrFun (heat_mul (N := N) (s ^ 2) (t - s ^ 2)) x) y
  rw [Matrix.mul_apply, add_sub_cancel] at h1
  change ∑ z, heat N (s ^ 2) x z * (heat N (t - s ^ 2) z y * _) = heat N t x y * _
  rw [← h1, sum_mul]
  exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm

private theorem integral_rpow_eq {ε s R : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hs : 0 < s) (hsR : s ≤ R) :
    subordConst ε * ∫ t in Ioc (s ^ 2) (R ^ 2), t ^ (-1 - alphaExp ε / 2) = cutMass ε s - cutMass ε R := by
  have hR := hs.trans_le hsR
  have hi (x : TorusSite 1) : IntegrableOn (fun t => torusHeatKernel 1 t x * t ^ (-1 - alphaExp ε / 2)) (Ioc (s ^ 2) (R ^ 2)) := by
    simpa only [sub_zero] using (integrableOn_heat (ε := ε) hε hs (sq_nonneg s) x).mono_set (Ioc_subset_Ioi_self : Ioc (s ^ 2) (R ^ 2) ⊆ _)
  have h1 : ∑ x : TorusSite 1, torusWindowKernel 1 ε s (.ofReal R) x = cutMass ε s - cutMass ε R := by
    simp only [torusWindowKernel_ofReal 1 ε s hR]
    rw [sum_sub_distrib, Periodisation.sum_torusCutKernel 1 hε (by linarith) hs, Periodisation.sum_torusCutKernel 1 hε (by linarith) hR]
  rw [← h1]
  simp only [window_eq hε hs hsR]
  rw [← mul_sum, ← integral_finsetSum _ fun x _ => hi x]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  change _ = ∑ x : TorusSite 1, torusHeatKernel 1 t x * t ^ (-1 - alphaExp ε / 2)
  rw [← sum_mul, Kernels.sum_torusHeatKernel, one_mul]

omit [NeZero N] in
private theorem exp_le {R a : ℝ} (hR : 0 < R) (haR : a * R ≤ 1) (x : TorusSite N) : Real.exp (a * torusNorm x) ≤ Real.exp (torusNorm x / R) := by
  rw [Real.exp_le_exp, le_div_iff₀ hR]
  have := mul_le_mul_of_nonneg_right haR (FiniteSet.torusNorm_nonneg x)
  linarith

/-- `∑ₓ e^{a|x|} 𝓛(x) ≤ C d_s`. -/
theorem sum_layer_le {ε s R a : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hs : 0 < s) (hsR : s ≤ R) (hR : 1 ≤ R) (haR : a * R ≤ 1) :
    ∑ x, Real.exp (a * torusNorm x) * layerKernel N ε s R x ≤ heatConst * cutMass ε s := by
  have hR0 : 0 < R := hs.trans_le hsR
  have hle : s ^ 2 ≤ R ^ 2 := by gcongr
  have hc := subordConst_nonneg hε hε1
  have hi (x : TorusSite N) := ((integrableOn_heat (ε := ε) hε hs le_rfl x).mono_set (Ioc_subset_Ioi_self : Ioc (s ^ 2) (R ^ 2) ⊆ _)).const_mul (Real.exp (a * torusNorm x))
  have e (x : TorusSite N) : Real.exp (a * torusNorm x) * layerKernel N ε s R x =
      subordConst ε * ∫ t in Ioc (s ^ 2) (R ^ 2), Real.exp (a * torusNorm x) * (torusHeatKernel N (t - s ^ 2) x * t ^ (-1 - alphaExp ε / 2)) := by
    rw [layerKernel, integral_const_mul]
    ring
  simp only [e]
  rw [← mul_sum, ← integral_finsetSum _ fun x _ => hi x]
  have i1 : IntegrableOn (fun t : ℝ => t ^ (-1 - alphaExp ε / 2)) (Ioc (s ^ 2) (R ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by rw [alphaExp]; linarith) (by positivity)).mono_set Ioc_subset_Ioi_self
  have h1 : ∫ t in Ioc (s ^ 2) (R ^ 2), ∑ x : TorusSite N, Real.exp (a * torusNorm x) * (torusHeatKernel N (t - s ^ 2) x * t ^ (-1 - alphaExp ε / 2)) ≤
      ∫ t in Ioc (s ^ 2) (R ^ 2), heatConst * t ^ (-1 - alphaExp ε / 2) := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun x _ => hi x) (i1.const_mul _) measurableSet_Ioc fun t ht => ?_
    simp only [← mul_assoc]
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ((sq_nonneg s).trans ht.1.le) _)
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (exp_le hR0 haR x) (Kernels.torusHeatKernel_nonneg N (by linarith [ht.1]) x)) ?_
    exact sum_exp_mul_heat_le N hR (by linarith [ht.1]) (by linarith [ht.2, sq_nonneg s])
  refine (mul_le_mul_of_nonneg_left h1 hc).trans ?_
  rw [integral_const_mul, mul_left_comm, integral_rpow_eq hε hε1 hs hsR]
  refine mul_le_mul_of_nonneg_left ?_ heatConst_pos.le
  linarith [Mobility.cutMass_nonneg (ε := ε) (by linarith) hR0]

/-- `∑ₓ e^{a|x|} D_{s,R}(x) ≤ C d_s`. -/
theorem sum_window_le {ε s R a : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hs : 0 < s) (hsR : s ≤ R) (hR : 1 ≤ R) (haR : a * R ≤ 1) :
    ∑ x : TorusSite N, Real.exp (a * torusNorm x) * torusWindowKernel N ε s (.ofReal R) x ≤ heatConst * cutMass ε s := by
  have hR0 : 0 < R := hs.trans_le hsR
  have h := sum_mul_window_le (N := N) hε hε1 hs hsR (fun x => Real.exp (a * torusNorm x)) (A := heatConst) (B := 0) le_rfl fun t ht htR => by
    have ht0 : 0 ≤ t := (sq_nonneg s).trans ht.le
    rw [zero_mul, add_zero]
    exact le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (exp_le hR0 haR x) (Kernels.torusHeatKernel_nonneg N ht0 x)) (sum_exp_mul_heat_le N hR ht0 htR)
  rw [mul_zero, zero_mul, add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ heatConst_pos.le)
  linarith [Mobility.cutMass_nonneg (ε := ε) (by linarith) hR0]

/-- `∑ₓ e^{a|x|} K_s^{1/2}(x) ≤ C` for `s ≤ R`. -/
theorem sum_smooth_le {s R a : ℝ} (hsR : s ^ 2 / 2 ≤ R ^ 2) (hR : 1 ≤ R) (haR : a * R ≤ 1) :
    ∑ x : TorusSite N, Real.exp (a * torusNorm x) * torusHeatKernel N (s ^ 2 / 2) x ≤ heatConst :=
  le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (exp_le (one_pos.trans_le hR) haR x) (Kernels.torusHeatKernel_nonneg N (by positivity) x))
    (sum_exp_mul_heat_le N hR (by positivity) hsR)

/-- **Young's inequality with the weight of `|·|_*`.** -/
theorem starNormSq_conv_le {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (x₀ : TorusSite N) (k b : TorusField N) (hk : ∀ x, 0 ≤ k x) :
    starNormSq c R x₀ (Matrix.circulant k *ᵥ b) ≤ (∑ x, Real.exp (c / R * torusNorm x) * k x) ^ 2 * starNormSq c R x₀ b := by
  set K : TorusField N := fun x => Real.exp (c / R * torusNorm x) * k x with hK
  have hK0 (x : TorusSite N) : 0 ≤ K x := mul_nonneg (Real.exp_pos _).le (hk x)
  set S := ∑ x, K x with hS
  let g : TorusField N := fun y => Real.exp (c / R * torusNorm (y - x₀)) * |b y|
  have hg (y : TorusSite N) : g y ^ 2 = Real.exp (2 * c * torusNorm (y - x₀) / R) * b y ^ 2 := by
    simp only [g]
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have row (x : TorusSite N) : ∑ y, K (x - y) = S := (Equiv.subLeft x).sum_comp K
  have col (y : TorusSite N) : ∑ x, K (x - y) = S := (Equiv.subRight y).sum_comp K
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => hK0 x
  have h1 (x : TorusSite N) : Real.exp (2 * c * torusNorm (x - x₀) / R) * (Matrix.circulant k *ᵥ b) x ^ 2 ≤ S * ∑ y, K (x - y) * g y ^ 2 := by
    have h2 : Real.exp (c / R * torusNorm (x - x₀)) * |(Matrix.circulant k *ᵥ b) x| ≤ ∑ y, K (x - y) * g y := by
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      change _ * |k (x - y) * b y| ≤ _
      rw [abs_mul, abs_of_nonneg (hk _)]
      have h3 : Real.exp (c / R * torusNorm (x - x₀)) ≤ Real.exp (c / R * torusNorm (x - y)) * Real.exp (c / R * torusNorm (y - x₀)) := by
        rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
        have h4 := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
        rw [sub_add_sub_cancel] at h4
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      calc _ ≤ Real.exp (c / R * torusNorm (x - y)) * Real.exp (c / R * torusNorm (y - x₀)) * (k (x - y) * |b y|) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg (hk _) (abs_nonneg _))
        _ = K (x - y) * g y := by simp only [K, g]; ring
    have h5 : Real.exp (2 * c * torusNorm (x - x₀) / R) * (Matrix.circulant k *ᵥ b) x ^ 2 = (Real.exp (c / R * torusNorm (x - x₀)) * |(Matrix.circulant k *ᵥ b) x|) ^ 2 := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [h5]
    refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) h2 2).trans ?_
    rw [← row x]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun y _ => hK0 _) (fun y _ => mul_nonneg (hK0 _) (sq_nonneg _)) fun y _ => le_of_eq (by ring)
  calc _ ≤ ∑ x, S * ∑ y, K (x - y) * g y ^ 2 := sum_le_sum fun x _ => h1 x
    _ = S * ∑ y, (∑ x, K (x - y)) * g y ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
    _ = S ^ 2 * starNormSq c R x₀ b := by
        simp only [col, hg]
        rw [← mul_sum, starNormSq]
        ring

end Phi44Eps.Proofs.LongLengths
