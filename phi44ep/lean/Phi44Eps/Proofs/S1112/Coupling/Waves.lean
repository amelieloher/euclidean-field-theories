module

public import Phi44Eps.Proofs.Foundations.SmoothNoise.Kernels
public import Phi44Eps.Proofs.S1112.Coupling.Moments
public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.SmoothNoise.GaussianSpan
import Phi44Eps.Proofs.Foundations.SmoothNoise.Isonormal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Waves with different spectral densities in one Hilbert space

Paper `paper/phi44eps.tex`, line 3972: the noises on the lattice and on `ℝ³` are driven by one white noise. Here both are images of vectors `κ_w(t,z) = 1_{u>t} √w_u(p) e^{i⟨p,z⟩}` of `L²([0,1] × ℝ³)` under one isonormal
process. The scalar products of the vectors with one density are the spectral covariances (`inner_vec`), and the distance of the vectors with two densities is the distance of the square roots of the densities (`enorm_vec_sub_le`).
The calculation of the scalar product is that of `Foundations/SmoothNoise/Kernels`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace Topology ComplexConjugate

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.SmoothNoise

/-- The Hilbert space of the noises. -/
abbrev HW : Type := Lp ℂ 2 (slab 0 1 (volume : Measure Space))

private noncomputable def wave (z p : Space) : ℂ := Complex.exp ((⟪p, z⟫_ℝ : ℝ) * Complex.I)

private theorem norm_wave (z p : Space) : ‖wave z p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem measurable_wave (z : Space) : Measurable (wave z) := by
  unfold wave
  have : Continuous fun p : Space => ⟪p, z⟫_ℝ := continuous_id.inner continuous_const
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp this).mul continuous_const)).measurable

/-- The vector as a function. -/
private noncomputable def vf (w : ℝ → Space → ℝ) (t : ℝ) (z : Space) (x : ℝ × Space) : ℂ := (Ioi t).indicator (fun _ => (Real.sqrt (w x.1 x.2) : ℂ) * wave z x.2) x.1

private theorem measurable_vf {w : ℝ → Space → ℝ} (hw : Measurable (Function.uncurry w)) (t : ℝ) (z : Space) : Measurable (vf w t z) := by
  have e : vf w t z = (Prod.fst ⁻¹' Ioi t).indicator fun x => (Real.sqrt (w x.1 x.2) : ℂ) * wave z x.2 := by
    funext x
    by_cases h : x.1 ∈ Ioi t <;> simp [vf, h]
  rw [e]
  exact ((Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hw)).mul ((measurable_wave z).comp measurable_snd)).indicator (measurable_fst measurableSet_Ioi)

/-- The basic estimate. -/
private theorem lintegral_sq_le {f : ℝ × Space → ℂ} (hf : Measurable f) {t : ℝ} {G : Space → ℝ≥0∞} (h0 : ∀ x : ℝ × Space, x.1 ≤ t → f x = 0)
    (h : ∀ x : ℝ × Space, x.1 ∈ Ioc t 1 → ‖f x‖ₑ ^ 2 ≤ G x.2) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂slab 0 1 volume ≤ ENNReal.ofReal (1 - t) * ∫⁻ p, G p := by
  rw [slab, lintegral_prod _ (hf.enorm.pow_const 2).aemeasurable]
  have h1 : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), ∫⁻ p, ‖f (u, p)‖ₑ ^ 2 ≤ (Ioc t 1).indicator (fun _ => ∫⁻ p, G p) u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    by_cases hut : t < u
    · rw [indicator_of_mem (mem_Ioc.2 ⟨hut, hu.2⟩)]
      exact lintegral_mono fun p => h (u, p) ⟨hut, hu.2⟩
    · have e (p : Space) : ‖f (u, p)‖ₑ ^ 2 = 0 := by rw [h0 (u, p) (not_lt.1 hut)]; simp
      simp [e]
  refine (lintegral_mono_ae h1).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_)
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, mul_comm]

private theorem memLp_of_lt {f : ℝ × Space → ℂ} (hf : Measurable f) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂slab 0 1 volume ≠ ⊤) : MemLp f 2 (slab 0 1 (volume : Measure Space)) := by
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 ⟨(hf.norm.pow_const 2).aestronglyMeasurable, lt_of_eq_of_lt (lintegral_congr fun x => ?_) h.lt_top⟩
  rw [enorm_pow, enorm_norm]

private theorem enorm_toLp_sq {f : ℝ × Space → ℂ} (h : MemLp f 2 (slab 0 1 (volume : Measure Space))) : ‖h.toLp f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂slab 0 1 volume := by
  rw [Lp.enorm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) h.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable {K : ℕ → ℝ} {w w' : ℝ → Space → ℝ}

private theorem enorm_vf_sq (hw0 : ∀ u p, 0 ≤ w u p) {t : ℝ} (z : Space) (x : ℝ × Space) (hx : t < x.1) : ‖vf w t z x‖ₑ ^ 2 = ENNReal.ofReal (w x.1 x.2) := by
  rw [vf, indicator_of_mem (mem_Ioi.2 hx), enorm_mul, ← ofReal_norm (wave z x.2), norm_wave, ENNReal.ofReal_one, mul_one, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hw0 _ _)]

private theorem memLp_vf (hw : IsDensity K 0 1 (volume : Measure Space) w) {t : ℝ} (z : Space) : MemLp (vf w t z) 2 (slab 0 1 (volume : Measure Space)) := by
  refine memLp_of_lt (measurable_vf hw.measurable t z) (ne_top_of_le_ne_top (b := ENNReal.ofReal 1 * ENNReal.ofReal (K 0)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_)
  rw [slab, lintegral_prod _ ((measurable_vf hw.measurable t z).enorm.pow_const 2).aemeasurable]
  have h1 : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), ∫⁻ p, ‖vf w t z (u, p)‖ₑ ^ 2 ≤ ENNReal.ofReal (K 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    obtain ⟨hi, hK⟩ := hw.moment u hu 0
    simp only [pow_zero, one_mul] at hi hK
    refine le_trans (lintegral_mono fun p => ?_) ((ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun p => hw.nonneg u p)).symm.le.trans (ENNReal.ofReal_le_ofReal hK))
    by_cases h : t < u
    · exact (enorm_vf_sq hw.nonneg z (u, p) h).le
    · simp [vf, h]
  refine (lintegral_mono_ae h1).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, mul_comm]

/-- The vector `κ_w(t,z)`. -/
noncomputable def vec (hw : IsDensity K 0 1 (volume : Measure Space) w) (t : ℝ) (z : Space) : HW := (memLp_vf hw (t := t) z).toLp _

/-- **The distance of the vectors of two densities.** -/
theorem enorm_vec_sub_le {K' : ℕ → ℝ} (hw : IsDensity K 0 1 (volume : Measure Space) w) (hw' : IsDensity K' 0 1 (volume : Measure Space) w') {t : ℝ} (z : Space) {G : Space → ℝ≥0∞}
    (h : ∀ u ∈ Ioc t 1, ∀ p, ENNReal.ofReal ((Real.sqrt (w u p) - Real.sqrt (w' u p)) ^ 2) ≤ G p) : ‖vec hw t z - vec hw' t z‖ₑ ^ 2 ≤ ENNReal.ofReal (1 - t) * ∫⁻ p, G p := by
  rw [vec, vec, ← MemLp.toLp_sub, enorm_toLp_sq]
  refine lintegral_sq_le ((measurable_vf hw.measurable t z).sub (measurable_vf hw'.measurable t z)) (fun x hx => ?_) fun x hx => ?_
  · simp [vf, not_lt.2 hx]
  · refine le_trans (le_of_eq ?_) (h x.1 hx x.2)
    rw [Pi.sub_apply, vf, vf, indicator_of_mem (mem_Ioi.2 hx.1), indicator_of_mem (mem_Ioi.2 hx.1), ← sub_mul, enorm_mul, ← ofReal_norm (wave z x.2), norm_wave, ENNReal.ofReal_one, mul_one, ← Complex.ofReal_sub, ← ofReal_norm,
      Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **The scalar products of the vectors of one density.** -/
theorem inner_vec (hw : IsDensity K 0 1 (volume : Measure Space) w) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (z z' : Space) :
    ⟪vec hw r z, vec hw s z'⟫_ℝ = spectralNoiseCov volume w 1 (r, z) (s, z') := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (vec hw r z) (vec hw s z')
  rw [L2.inner_def]
  have e : (fun x => ⟪vec hw r z x, vec hw s z' x⟫_ℝ) =ᵐ[slab 0 1 volume] fun x => (Ioi (max r s)).indicator (fun u => w u x.2 * Real.cos ⟪x.2, z - z'⟫_ℝ) x.1 := by
    filter_upwards [(memLp_vf hw (t := r) z).coeFn_toLp, (memLp_vf hw (t := s) z').coeFn_toLp] with x h1 h2
    rw [vec, vec, h1, h2]
    by_cases hx : max r s < x.1
    · have hx1 : r < x.1 := (le_max_left _ _).trans_lt hx
      have hx2 : s < x.1 := (le_max_right _ _).trans_lt hx
      rw [indicator_of_mem (mem_Ioi.2 hx), Complex.inner]
      simp only [vf, indicator_of_mem (mem_Ioi.2 hx1), indicator_of_mem (mem_Ioi.2 hx2)]
      have h3 : wave z' x.2 * conj (wave z x.2) = wave (z' - z) x.2 := by
        rw [wave, wave, wave, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, h3, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw.nonneg _ _), Complex.re_ofReal_mul, wave, Complex.exp_ofReal_mul_I_re,
        ← neg_sub z z', inner_neg_right, Real.cos_neg]
    · rw [indicator_of_notMem (show x.1 ∉ Ioi (max r s) from hx)]
      rcases le_max_iff.1 (not_lt.1 hx) with h | h
      · simp [vf, not_lt.2 h]
      · simp [vf, not_lt.2 h]
  rw [integral_congr_ae e]
  have hint' := hint.congr e
  rw [slab] at hint' ⊢
  rw [integral_prod _ hint']
  have e2 (u : ℝ) : ∫ p, (Ioi (max r s)).indicator (fun u => w u p * Real.cos ⟪p, z - z'⟫_ℝ) u = (Ioi (max r s)).indicator (fun u => ∫ p, w u p * Real.cos ⟪p, z - z'⟫_ℝ) u := by
    by_cases h : u ∈ Ioi (max r s)
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, integral_zero]
  simp only [e2]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, spectralNoiseCov, intervalIntegral.integral_of_le (max_le hr.2 hs.2)]
  congr 2
  ext u
  simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hr.1.trans (le_max_left _ _)).trans h.1.le, h.2⟩⟩

/-- The constants of the Gaussian moments. -/
noncomputable def gmo (b : ℝ) : ℝ≥0∞ := gaussianMoment ⌈b⌉₊ ^ (1 / (⌈b⌉₊ : ℝ))

theorem gmo_ne_top (b : ℝ) : gmo b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (gaussianMoment_ne_top _)

/-- **An isonormal process with its moments.** -/
theorem exists_isonormal_moments : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : HW → Ω → ℝ), IsProbabilityMeasure P ∧ (∀ h, Measurable (U h)) ∧ IsGaussianProcess U P ∧ (∀ h, ∫ ω, U h ω ∂P = 0) ∧
    (∀ h h', ∫ ω, U h ω * U h' ω ∂P = ⟪h, h'⟫_ℝ) ∧ ∀ (h h' : HW) (b : ℝ), 1 ≤ b → nm P b (fun ω => ‖U h ω - U h' ω‖ₑ) ≤ gmo b * ‖h - h'‖ₑ := by
  obtain ⟨Ω, _, P, U, hP, hG, h0, hcov⟩ := exists_isonormal HW
  refine ⟨Ω, _, P, fun h ω => U h ω, hP, fun h => (Lp.stronglyMeasurable (U h)).measurable, hG, h0, hcov, fun h h' b hb => ?_⟩
  have hb0 : 0 < b := one_pos.trans_le hb
  have hn : 0 < (⌈b⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.2 hb0
  have hm : Measurable fun ω => ‖U h ω - U h' ω‖ₑ := ((Lp.stronglyMeasurable (U h)).measurable.sub (Lp.stronglyMeasurable (U h')).measurable).enorm
  refine (nm_le_nm hb0 (Nat.le_ceil b) hm).trans ?_
  have h1 := lintegral_pow_of_mem_graph (κ := fun h : HW => h) (X := fun h => U h) (fun i j => U.inner_map_map i j) hG h0 (mem_graph (fun h : HW => h) (fun h => U h) (h - h')) ⌈b⌉₊
  refine nm_le_of_lintegral hn (le_of_eq ?_)
  have h2 : ∀ᵐ ω ∂P, ‖U h ω - U h' ω‖ₑ ^ (⌈b⌉₊ : ℝ) = ‖U (h - h') ω‖ₑ ^ ⌈b⌉₊ := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (U h) (U h')] with ω hω
    rw [hω, Pi.sub_apply, ENNReal.rpow_natCast]
  rw [lintegral_congr_ae h2, h1, ENNReal.mul_rpow_of_nonneg _ _ hn.le, gmo, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn.ne', ENNReal.rpow_one, ENNReal.rpow_natCast, ofReal_norm, mul_comm]

end Phi44Eps.Proofs.ObsCoupling
