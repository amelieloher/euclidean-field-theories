module

public import Phi44Eps.Proofs.S19.Gauss.Quartic
public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Gauss.QuadBound
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Means of squares under the law of the observation

Paper `paper/phi44eps.tex`, lines 8336–8349 and 8366–8375: the means of `|𝒬v'|²`, `|(𝒬-𝒬₂)v̄|²` and `|𝒬(v̄-v')|²`. The last one uses the smallness of `v̄ - v'` in `L²`; the weight `w_r^{16}` is removed with
`w_r^{16} ≤ ε⁻¹ + ε w_r^{40}` and with `|v̄ - v'| ≤ 2v₊`.
-/

public section

open Finset MeasureTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.GaussReduction

theorem norm_toLp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp‖ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem sum_norm_toLp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} [NeZero N] {f : Ω → TorusField N} (hf : ∀ x, MemLp (fun ω => f ω x) 2 μ) :
    ∑ x, ‖(hf x).toLp‖ ^ 2 = ∫ ω, sqNorm (f ω) ∂μ := by
  simp only [norm_toLp_sq, sqNorm]
  exact (integral_finsetSum _ fun x _ => (hf x).integrable_sq).symm

variable {B : UpperBlock} {C c : ℝ} {h : B.Fld} {J : B.Fld → B.Mat}

/-- `v̄ - v'`. -/
@[expose] noncomputable def vdiff (B : UpperBlock) (J : B.Fld → B.Mat) (v k : B.Fld) : B.Fld := B.vbar v - B.v' J v k

theorem abs_vdiff_le (H : BlockBds C c B) (hJ : B.IsTransport h J) (v k : B.Fld) (x : TorusSite B.N) : |vdiff B J v k x| ≤ 2 * vplus B v x := by
  refine (abs_sub _ _).trans ?_
  linarith [abs_vbar_le H v x, abs_v'_le H hJ v k x]

theorem continuous_v' (hJ : B.IsTransport h J) (v : B.Fld) : Continuous (B.v' J v) := (hJ.continuous.matrix_mulVec continuous_const).const_smul B.ρ

theorem continuous_Q (H : BlockBds C c B) : Continuous B.Q := (continuous_const.sub (Transport.continuous_G H.contractive)).const_smul B.d

theorem abs_Q_le (H : BlockBds C c B) (k : B.Fld) (x y : TorusSite B.N) : |B.Q k x y| ≤ B.d * B.G 0 x y := by
  have hB := H.contractive
  have h1 := Transport.G_nonneg hB k x y
  have h2 := Transport.G_le hB k x y
  change |B.d * (B.G 0 x y - B.G k x y)| ≤ _
  rw [abs_of_nonneg (mul_nonneg H.d_pos.le (sub_nonneg.2 h2))]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ h1) H.d_pos.le

private theorem memLp_bounded (H : BlockBds C c B) {F : B.Fld → ℝ} (hF : Continuous F) {K : ℝ} (hK : ∀ k, |F k| ≤ K) : MemLp F 2 (B.obs h) :=
  have _hP := Transport.isProbabilityMeasure_obs H.contractive h
  MemLp.of_bound hF.aestronglyMeasurable K (ae_of_all _ hK)

theorem memLp_v' (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) (x : TorusSite B.N) : MemLp (fun k => B.v' J v k x) 2 (B.obs h) :=
  memLp_bounded H ((continuous_apply x).comp (continuous_v' hJ v)) fun k => abs_v'_le H hJ v k x

theorem memLp_vdiff (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) (x : TorusSite B.N) : MemLp (fun k => vdiff B J v k x) 2 (B.obs h) :=
  memLp_bounded H ((continuous_apply x).comp (continuous_const.sub (continuous_v' hJ v))) fun k => abs_vdiff_le H hJ v k x

theorem memLp_Qv' (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) (x : TorusSite B.N) : MemLp (fun k => (B.Q k *ᵥ B.v' J v k) x) 2 (B.obs h) := by
  refine memLp_bounded H ((continuous_apply x).comp ((continuous_Q H).matrix_mulVec (continuous_v' hJ v))) (K := ∑ y, B.d * B.G 0 x y * vplus B v y) fun k => ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_Q_le H k x y) (abs_v'_le H hJ v k y) (abs_nonneg _) (mul_nonneg H.d_pos.le (Transport.G_nonneg H.contractive 0 x y))

theorem memLp_quad_energy {X : Type*} [Fintype X] [DecidableEq X] {U : (X → ℝ) → ℝ} (hE : IsGibbsEnergy U) (a : X → X → ℝ) : MemLp (fun k => quad a k) 2 (gibbsMeasure U) := by
  refine memLp_quad a fun z => ?_
  have h1 : AEStronglyMeasurable (fun k : X → ℝ => k z) (gibbsMeasure U) := (measurable_pi_apply z).aestronglyMeasurable
  refine (integrable_norm_rpow_iff h1 (by norm_num) (by norm_num)).1 ?_
  refine (hE.moments 4).mono' (by fun_prop : Measurable fun k : X → ℝ => ‖k z‖ ^ (4 : ℝ≥0∞).toReal).aestronglyMeasurable (ae_of_all _ fun k => ?_)
  have h2 : ‖k z‖ ≤ ‖k‖ := norm_le_pi_norm k z
  rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (by positivity)]
  norm_num
  exact pow_le_pow_left₀ (abs_nonneg _) h2 4

theorem memLp_quad_obs (H : BlockBds C c B) (h : B.Fld) (a : TorusSite B.N → TorusSite B.N → ℝ) : MemLp (fun k => quad a k) 2 (B.obs h) := by
  rw [Transport.obs_eq H.contractive h]
  exact memLp_quad_energy (Transport.isPerturbation H.contractive h).energy a

/-- The mean of a function that is bounded by the quadratic form with the weight `w_r^{40}`. -/
private theorem integral_weight_le (H : BlockBds C c B) (h f : B.Fld) {F G : B.Fld → ℝ} (h0 : ∀ k, 0 ≤ F k) (hG : Integrable G (B.obs h)) {a : ℝ} (ha : 0 ≤ a) (hF : ∀ k, F k ≤ G k + a * ∑ y, B.wr k y ^ 40 * f y ^ 2) :
    ∫ k, F k ∂B.obs h ≤ ∫ k, G k ∂B.obs h + a * (C * B.normSq h f) := by
  have i1 (y : TorusSite B.N) : Integrable (fun k => B.wr k y ^ 40 * f y ^ 2) (B.obs h) := (H.size_integrable h y).mul_const _
  have i2 : Integrable (fun k => a * ∑ y, B.wr k y ^ 40 * f y ^ 2) (B.obs h) := (integrable_finsetSum _ fun y _ => i1 y).const_mul a
  refine (integral_mono_of_nonneg (ae_of_all _ h0) (hG.add i2) (ae_of_all _ hF)).trans ?_
  rw [integral_add' hG i2, integral_const_mul, integral_finsetSum _ fun y _ => i1 y]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ ha) _
  rw [UpperBlock.normSq, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [integral_mul_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H.size_le h y) (sq_nonneg _)

private theorem weight_mono (H : BlockBds C c B) (k : B.Fld) {f g : B.Fld} (hfg : ∀ y, |f y| ≤ g y) {p : ℕ} (hp : p ≤ 40) : ∑ y, B.wr k y ^ p * f y ^ 2 ≤ ∑ y, B.wr k y ^ 40 * g y ^ 2 :=
  sum_le_sum fun y _ => mul_le_mul (pow_le_pow_right₀ (one_le_wr H k y) hp) (sq_le_sq' (by linarith [neg_abs_le (f y), hfg y]) ((le_abs_self _).trans (hfg y))) (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_wr H k y)) _)

/-- `E|𝒬v'|² ≤ C ε² ‖v‖_h²`. -/
theorem integral_Qv'_le (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) :
    ∫ k, sqNorm (B.Q k *ᵥ B.v' J v k) ∂B.obs h ≤ C * B.ε ^ 2 * (C * B.normSq h (vplus B v)) := by
  have hC := zero_le_one.trans H.one_le_C
  have h1 := integral_weight_le H h (vplus B v) (F := fun k => sqNorm (B.Q k *ᵥ B.v' J v k)) (G := fun _ => 0) (fun k => sum_nonneg fun _ _ => sq_nonneg _) (integrable_zero _ _ _) (a := C * B.ε ^ 2) (by positivity)
    fun k => by
      rw [zero_add]
      exact (H.Q_row k _).trans (mul_le_mul_of_nonneg_left (weight_mono H k (abs_v'_le H hJ v k) (by norm_num)) (by positivity))
  rwa [integral_zero, zero_add] at h1

/-- `E|(𝒬-𝒬₂)v̄|² ≤ C ε⁴ ‖v‖_h²`. -/
private theorem integral_Q_sub_le (H : BlockBds C c B) (h v : B.Fld) : ∫ k, sqNorm ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) ∂B.obs h ≤ C * B.ε ^ 4 * (C * B.normSq h (vplus B v)) := by
  have hC := zero_le_one.trans H.one_le_C
  have h1 := integral_weight_le H h (vplus B v) (F := fun k => sqNorm ((B.Q k - B.Q₂ k) *ᵥ B.vbar v)) (G := fun _ => 0) (fun k => sum_nonneg fun _ _ => sq_nonneg _) (integrable_zero _ _ _) (a := C * B.ε ^ 4)
    (by positivity) fun k => by
      rw [zero_add]
      exact (H.Q_sub k _).trans (mul_le_mul_of_nonneg_left (weight_mono H k (abs_vbar_le H v) (by norm_num)) (by positivity))
  rwa [integral_zero, zero_add] at h1

/-- The removal of the weight: `W^{16} ≤ ε⁻¹ + ε W^{40}` for `W ≥ 1`. -/
private theorem weight_split {W ε : ℝ} (hW : 1 ≤ W) (hε : 0 < ε) : W ^ 16 ≤ ε⁻¹ + ε * W ^ 40 := by
  have h1 : W ^ 32 ≤ W ^ 40 := pow_le_pow_right₀ hW (by norm_num)
  have h2 : 2 * W ^ 16 ≤ ε⁻¹ + ε * W ^ 32 := by
    have h3 : 0 ≤ ε * (W ^ 16 - ε⁻¹) ^ 2 := by positivity
    have h4 : ε * (W ^ 16 - ε⁻¹) ^ 2 = ε * W ^ 32 - 2 * W ^ 16 + ε⁻¹ := by
      field_simp
      ring
    linarith
  have h5 : 0 ≤ W ^ 16 := by positivity
  have h6 : ε * W ^ 32 ≤ ε * W ^ 40 := mul_le_mul_of_nonneg_left h1 hε.le
  linarith

/-- `E|𝒬(v̄-v')|²` in terms of `E|v̄-v'|²`. -/
private theorem integral_Q_vdiff_le (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) :
    ∫ k, sqNorm (B.Q k *ᵥ vdiff B J v k) ∂B.obs h ≤ C * B.ε * ∫ k, sqNorm (vdiff B J v k) ∂B.obs h + 4 * C * B.ε ^ 3 * (C * B.normSq h (vplus B v)) := by
  have hC := zero_le_one.trans H.one_le_C
  have hε := H.eps_pos
  have iz : Integrable (fun k => sqNorm (vdiff B J v k)) (B.obs h) := integrable_finsetSum _ fun x _ => (memLp_vdiff H hJ v x).integrable_sq
  have h1 := integral_weight_le H h (vplus B v) (F := fun k => sqNorm (B.Q k *ᵥ vdiff B J v k)) (G := fun k => C * B.ε * sqNorm (vdiff B J v k)) (fun k => sum_nonneg fun _ _ => sq_nonneg _) (iz.const_mul _)
    (a := 4 * C * B.ε ^ 3) (by positivity) fun k => by
      refine (H.Q_row k _).trans ?_
      have h2 (y : TorusSite B.N) : B.wr k y ^ 16 * vdiff B J v k y ^ 2 ≤ B.ε⁻¹ * vdiff B J v k y ^ 2 + 4 * B.ε * (B.wr k y ^ 40 * vplus B v y ^ 2) := by
        have h3 : vdiff B J v k y ^ 2 ≤ (2 * vplus B v y) ^ 2 := sq_le_sq' (by linarith [neg_abs_le (vdiff B J v k y), abs_vdiff_le H hJ v k y]) ((le_abs_self _).trans (abs_vdiff_le H hJ v k y))
        have h4 := one_le_wr H k y
        calc _ ≤ (B.ε⁻¹ + B.ε * B.wr k y ^ 40) * vdiff B J v k y ^ 2 := mul_le_mul_of_nonneg_right (weight_split h4 hε) (sq_nonneg _)
          _ = B.ε⁻¹ * vdiff B J v k y ^ 2 + B.ε * B.wr k y ^ 40 * vdiff B J v k y ^ 2 := by ring
          _ ≤ B.ε⁻¹ * vdiff B J v k y ^ 2 + B.ε * B.wr k y ^ 40 * (2 * vplus B v y) ^ 2 := by gcongr
          _ = _ := by ring
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => h2 y) (by positivity)).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sqNorm]
      field_simp
  rwa [integral_const_mul] at h1

/-- **The error `𝒬v' - 𝒬₂v̄` in `L²`.** -/
theorem integral_error_le (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) {Λ : ℝ} (hΛ : ∫ k, sqNorm (vdiff B J v k) ∂B.obs h ≤ Λ) :
    ∫ k, sqNorm (B.Q k *ᵥ B.v' J v k - B.Q₂ k *ᵥ B.vbar v) ∂B.obs h ≤ 2 * (C * B.ε * Λ) + 10 * C * B.ε ^ 3 * (C * B.normSq h (vplus B v)) := by
  have hC := zero_le_one.trans H.one_le_C
  have hε := H.eps_pos
  have hN := normSq_nonneg h (vplus B v)
  have hq (k : B.Fld) (x : TorusSite B.N) : (B.Q₂ k *ᵥ B.vbar v) x = quad (qcoef B v x) k := Q₂_mulVec B v k x
  have L1 (x : TorusSite B.N) : MemLp (fun k => (B.Q k *ᵥ vdiff B J v k) x) 2 (B.obs h) := by
    refine memLp_bounded H ((continuous_apply x).comp ((continuous_Q H).matrix_mulVec (continuous_const.sub (continuous_v' hJ v)))) (K := ∑ y, B.d * B.G 0 x y * (2 * vplus B v y)) fun k => ?_
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_Q_le H k x y) (abs_vdiff_le H hJ v k y) (abs_nonneg _) (mul_nonneg H.d_pos.le (Transport.G_nonneg H.contractive 0 x y))
  have L2 (x : TorusSite B.N) : MemLp (fun k => ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) x) 2 (B.obs h) := by
    have h1 : MemLp (fun k => (B.Q k *ᵥ B.vbar v) x) 2 (B.obs h) := by
      refine memLp_bounded H ((continuous_apply x).comp ((continuous_Q H).matrix_mulVec continuous_const)) (K := ∑ y, B.d * B.G 0 x y * vplus B v y) fun k => ?_
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (abs_Q_le H k x y) (abs_vbar_le H v y) (abs_nonneg _) (mul_nonneg H.d_pos.le (Transport.G_nonneg H.contractive 0 x y))
    have h2 := h1.sub (memLp_quad_obs H h (qcoef B v x))
    refine h2.ae_eq (ae_of_all _ fun k => ?_)
    rw [Pi.sub_apply, ← hq]
    exact (congrFun (Matrix.sub_mulVec (B.Q k) (B.Q₂ k) (B.vbar v)) x).symm
  have i1 : Integrable (fun k => sqNorm (B.Q k *ᵥ vdiff B J v k)) (B.obs h) := integrable_finsetSum _ fun x _ => (L1 x).integrable_sq
  have i2 : Integrable (fun k => sqNorm ((B.Q k - B.Q₂ k) *ᵥ B.vbar v)) (B.obs h) := integrable_finsetSum _ fun x _ => (L2 x).integrable_sq
  have h1 (k : B.Fld) : sqNorm (B.Q k *ᵥ B.v' J v k - B.Q₂ k *ᵥ B.vbar v) ≤ 2 * sqNorm (B.Q k *ᵥ vdiff B J v k) + 2 * sqNorm ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) := by
    simp only [sqNorm, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have e : (B.Q k *ᵥ B.v' J v k - B.Q₂ k *ᵥ B.vbar v) x = ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) x - (B.Q k *ᵥ vdiff B J v k) x := by
      simp only [vdiff, Matrix.mulVec_sub, Matrix.sub_mulVec, Pi.sub_apply]
      ring
    rw [e]
    nlinarith [sq_nonneg (((B.Q k - B.Q₂ k) *ᵥ B.vbar v) x + (B.Q k *ᵥ vdiff B J v k) x)]
  have h2 := integral_mono_of_nonneg (μ := B.obs h) (ae_of_all _ fun k => sum_nonneg fun _ _ => sq_nonneg _) ((i1.const_mul 2).add (i2.const_mul 2)) (ae_of_all _ h1)
  rw [integral_add' (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul] at h2
  have h3 := integral_Q_vdiff_le H hJ v
  have h4 := integral_Q_sub_le H h v
  have h5 : C * B.ε * ∫ k, sqNorm (vdiff B J v k) ∂B.obs h ≤ C * B.ε * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
  have h6 : C * B.ε ^ 4 * (C * B.normSq h (vplus B v)) ≤ C * B.ε ^ 3 * (C * B.normSq h (vplus B v)) := by
    have := pow_le_pow_of_le_one hε.le H.eps_le (by norm_num : 3 ≤ 4)
    gcongr
  refine h2.trans ?_
  linarith

end Phi44Eps.Proofs.GaussReduction
