module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Signed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.HeineCantor
import Phi44Eps.Proofs.S1112.Free.Heat

/-!
# From Fourier transforms to test functions

Paper `paper/phi44eps.tex`, line 4334: the equation e.ampl.D is an equation between measures. A function `ψ ∈ C_c(ℝ³)` is a uniform limit of superpositions of cosines `cos(q·(x - y))` (its convolutions with the heat kernel).
So a signed measure without sine transform is determined by its Fourier transform (`vintegral_eq_of_fourier`), and a derivative of the Fourier transforms in `r` is a derivative of the integrals of `ψ`, if the total variations
are bounded near `r` (`hasDerivAt_weak`).
-/

public section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.CovFlow

open FreeField

/-! ### Superpositions of cosines -/

/-- `x ↦ ∫ w(q,y) cos(q·(x - y)) d(q,y)`. -/
private noncomputable def wave (w : Space × Space → ℝ) (x : Space) : ℝ := ∫ p, w p * Real.cos ⟪p.1, x - p.2⟫ ∂(volume.prod volume)

private theorem heat_far {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {z : Space} (hz : δ ≤ ‖z‖) :
    heat s z ≤ 2 ^ (3 / 2 : ℝ) * (8 * s / δ ^ 2) * heat (2 * s) z := by
  have hp := Real.pi_pos
  have h1 : (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) = 2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
    rw [show 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) by ring, Real.mul_rpow (x := 2) (by norm_num) (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num)]
    norm_num
  have h2 : Real.exp (-(‖z‖ ^ 2 / (4 * s))) = Real.exp (-(‖z‖ ^ 2 / (4 * (2 * s)))) * Real.exp (-(‖z‖ ^ 2 / (4 * (2 * s)))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have h3 : Real.exp (-(‖z‖ ^ 2 / (4 * (2 * s)))) ≤ 8 * s / δ ^ 2 := by
    have h4 : 0 < δ ^ 2 / (8 * s) := by positivity
    have h5 : δ ^ 2 / (8 * s) ≤ ‖z‖ ^ 2 / (4 * (2 * s)) := by
      rw [show 4 * (2 * s) = 8 * s by ring]
      gcongr
    calc Real.exp (-(‖z‖ ^ 2 / (4 * (2 * s)))) ≤ Real.exp (-(δ ^ 2 / (8 * s))) := Real.exp_le_exp.2 (neg_le_neg h5)
      _ ≤ (δ ^ 2 / (8 * s))⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ h4 (by linarith [Real.add_one_le_exp (δ ^ 2 / (8 * s))])
      _ = _ := inv_div _ _
  rw [heat, heat, h1, h2]
  calc 2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * (Real.exp (-(‖z‖ ^ 2 / (4 * (2 * s)))) * Real.exp (-(‖z‖ ^ 2 / (4 * (2 * s))))) ≤
      2 ^ (3 / 2 : ℝ) * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) * (Real.exp (-(‖z‖ ^ 2 / (4 * (2 * s)))) * (8 * s / δ ^ 2)) := by gcongr
    _ = _ := by ring

theorem isCc_bounded {ψ : Space → ℝ} (hψ : IsCc ψ) : ∃ M : ℝ, 0 < M ∧ ∀ x, |ψ x| ≤ M := by
  obtain ⟨M, hM⟩ := hψ.1.bounded_above_of_compact_support hψ.2
  exact ⟨max M 1, by positivity, fun x => (hM x).trans (le_max_left _ _)⟩

/-- A function in `C_c(ℝ³)` is a uniform limit of superpositions of cosines. -/
private theorem exists_wave {ψ : Space → ℝ} (hψ : IsCc ψ) {η : ℝ} (hη : 0 < η) : ∃ w : Space × Space → ℝ, Integrable w (volume.prod volume) ∧ ∀ x, |wave w x - ψ x| ≤ η := by
  obtain ⟨M, hM0, hM⟩ := isCc_bounded hψ
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (hψ.2.uniformContinuous_of_continuous hψ.1) (η / 2) (by positivity)
  set K : ℝ := 2 * M * 2 ^ (3 / 2 : ℝ) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨s, hs, hsK⟩ : ∃ s : ℝ, 0 < s ∧ K * (8 * s / δ ^ 2) = η / 2 := ⟨η * δ ^ 2 / (16 * K), by positivity, by field_simp; ring⟩
  refine ⟨fun p => (2 * Real.pi)⁻¹ ^ 3 * Real.exp (-(s * ‖p.1‖ ^ 2)) * ψ p.2, ((integrable_gauss hs).const_mul _).mul_prod (hψ.1.integrable_of_hasCompactSupport hψ.2), fun x => ?_⟩
  have hint : Integrable ψ := hψ.1.integrable_of_hasCompactSupport hψ.2
  have h1 : wave (fun p => (2 * Real.pi)⁻¹ ^ 3 * Real.exp (-(s * ‖p.1‖ ^ 2)) * ψ p.2) x = ∫ z, heat s z * ψ (x - z) := by
    have hi : Integrable (fun p : Space × Space => (2 * Real.pi)⁻¹ ^ 3 * Real.exp (-(s * ‖p.1‖ ^ 2)) * ψ p.2 * Real.cos ⟪p.1, x - p.2⟫) (volume.prod volume) :=
      (((integrable_gauss hs).const_mul _).mul_prod hint).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
    rw [wave, integral_prod_symm _ hi, ← integral_sub_left_eq_self (fun z => heat s z * ψ (x - z)) volume x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [sub_sub_cancel]
    rw [heat_eq hs, mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only
    ring
  have hi1 : Integrable fun z => heat s z * ψ (x - z) :=
    (integrable_heat hs).mul_bdd (c := M) (Continuous.aestronglyMeasurable (hψ.1.comp (by fun_prop))) (.of_forall fun z => hM _)
  have h2 : ∫ z, heat s z * ψ (x - z) - heat s z * ψ x = wave (fun p => (2 * Real.pi)⁻¹ ^ 3 * Real.exp (-(s * ‖p.1‖ ^ 2)) * ψ p.2) x - ψ x := by
    rw [integral_sub hi1 ((integrable_heat hs).mul_const _), integral_mul_const, integral_heat_one hs, one_mul, h1]
  rw [← h2]
  have hb : Integrable fun z => η / 2 * heat s z + η / 2 * heat (2 * s) z := ((integrable_heat hs).const_mul _).add ((integrable_heat (by positivity)).const_mul _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb (.of_forall fun z => ?_)).trans_eq ?_
  · have hh := heat_nonneg hs.le z
    have hh2 := heat_nonneg (by positivity : 0 ≤ 2 * s) z
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hh, Real.norm_eq_abs]
    by_cases hz : ‖z‖ < δ
    · have h3 : |ψ (x - z) - ψ x| < η / 2 := by
        simpa [Real.dist_eq] using @hu (x - z) x (by simpa [dist_eq_norm] using hz)
      nlinarith [mul_nonneg hη.le hh2]
    · have h3 : |ψ (x - z) - ψ x| ≤ 2 * M := by linarith [abs_sub (ψ (x - z)) (ψ x), hM x, hM (x - z)]
      calc heat s z * |ψ (x - z) - ψ x| ≤ 2 ^ (3 / 2 : ℝ) * (8 * s / δ ^ 2) * heat (2 * s) z * (2 * M) := mul_le_mul (heat_far hs hδ (not_lt.1 hz)) h3 (abs_nonneg _) (by positivity)
        _ = K * (8 * s / δ ^ 2) * heat (2 * s) z := by rw [hK]; ring
        _ ≤ _ := by rw [hsK]; linarith [mul_nonneg hη.le hh]
  · rw [integral_add ((integrable_heat hs).const_mul _) ((integrable_heat (by positivity)).const_mul _), integral_const_mul, integral_const_mul, integral_heat_one hs,
      integral_heat_one (by positivity)]
    ring

section Wave

variable {w : Space × Space → ℝ} (hw : Integrable w (volume.prod volume))

include hw

private theorem continuous_wave : Continuous (wave w) := by
  refine continuous_of_dominated (bound := fun p => ‖w p‖) (fun x => ?_) (fun x => .of_forall fun p => ?_) hw.norm (.of_forall fun p => by fun_prop)
  · exact hw.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- The integral of a superposition of cosines is read off from the Fourier transform. -/
private theorem vintegral_wave {μ : SignedMeasure Space} (h : SineFree μ) :
    ∫ᵛ x, wave w x ∂•μ = ∫ p, w p * Real.cos ⟪p.1, p.2⟫ * signedFourier μ p.1 ∂(volume.prod volume) := by
  have := finite_variation μ
  have hi : Integrable (fun p : Space × (Space × Space) => w p.2 * Real.cos ⟪p.2.1, p.1 - p.2.2⟫) (μ.variation.prod (volume.prod volume)) :=
    (hw.comp_snd μ.variation).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  unfold wave
  rw [vintegral_integral_swap μ (volume.prod volume) (f := fun x p => w p * Real.cos ⟪p.1, x - p.2⟫) hi]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have e1 := VectorMeasure.integral_fun_smul (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (w p) fun x => Real.cos ⟪p.1, x - p.2⟫
  simp only [smul_eq_mul] at e1
  have e2 := integral_cos_add h p.1 (-⟪p.1, p.2⟫)
  simp only [neg_add_eq_sub, ← inner_sub_right, Real.cos_neg] at e2
  simp only [e1, e2, mul_assoc]

end Wave

private theorem abs_wave_sub_le {ψ : Space → ℝ} (hψ : IsCc ψ) {w : Space × Space → ℝ} (hw : Integrable w (volume.prod volume)) {η : ℝ} (hη : 0 < η) (h : ∀ x, |wave w x - ψ x| ≤ η)
    {μ : SignedMeasure Space} (hμ : SineFree μ) : |(∫ p, w p * Real.cos ⟪p.1, p.2⟫ * signedFourier μ p.1 ∂(volume.prod volume)) - ∫ᵛ x, ψ x ∂•μ| ≤ η * tv μ := by
  obtain ⟨M, hM0, hM⟩ := isCc_bounded hψ
  have hb (x : Space) : |wave w x| ≤ M + η := by linarith [abs_sub_abs_le_abs_sub (wave w x) (ψ x), h x, hM x]
  rw [← vintegral_wave hw hμ, ← VectorMeasure.integral_fun_sub (vintegrable μ (continuous_wave hw).aestronglyMeasurable hb) (vintegrable μ hψ.1.aestronglyMeasurable hM)]
  exact abs_vintegral_le μ hη.le h

/-- A signed measure is determined by its Fourier transform. -/
theorem vintegral_eq_of_fourier {μ ν : SignedMeasure Space} (hμ : SineFree μ) (hν : SineFree ν) (h : ∀ q, signedFourier μ q = signedFourier ν q) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    ∫ᵛ x, ψ x ∂•μ = ∫ᵛ x, ψ x ∂•ν := by
  have hT : 0 < tv μ + tv ν + 1 := by linarith [tv_nonneg μ, tv_nonneg ν]
  refine eq_of_abs_sub_le_all fun η hη => ?_
  obtain ⟨w, hw, hwψ⟩ := exists_wave hψ (div_pos hη hT)
  have h1 := abs_wave_sub_le hψ hw (div_pos hη hT) hwψ hμ
  have h2 := abs_wave_sub_le hψ hw (div_pos hη hT) hwψ hν
  simp only [h] at h1
  rw [abs_sub_comm] at h1
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hT]
  exact mul_le_mul_of_nonneg_left (by linarith) hη.le

theorem continuous_signedFourier (μ : SignedMeasure Space) : Continuous (signedFourier μ) := by
  have := finite_variation μ
  exact VectorMeasure.continuous_of_dominated (bound := fun _ => 1) (fun q => Continuous.aestronglyMeasurable (by fun_prop)) (fun q => .of_forall fun x => Real.abs_cos_le_one _)
    (integrable_const _) (.of_forall fun x => by fun_prop)

/-- A derivative of the Fourier transforms is a derivative of the integrals of `ψ ∈ C_c(ℝ³)`. -/
theorem hasDerivAt_weak {X Y : ℝ → SignedMeasure Space} {r M : ℝ} (hr : 0 < r) (hX : ∀ s, 0 < s → SineFree (X s)) (hY : ∀ s, 0 < s → SineFree (Y s))
    (hXM : ∀ᶠ s in 𝓝 r, tv (X s) ≤ M) (hYM : ∀ᶠ s in 𝓝 r, tv (Y s) ≤ M)
    (hd : ∀ s, 0 < s → ∀ q, HasDerivAt (fun s => signedFourier (X s) q) (signedFourier (Y s) q) s) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    HasDerivAt (fun s => ∫ᵛ x, ψ x ∂•X s) (∫ᵛ x, ψ x ∂•Y r) r := by
  obtain ⟨U, hU, hUo, hrU⟩ := eventually_nhds_iff.1 ((hXM.and hYM).and (eventually_gt_nhds hr))
  have hM0 : 0 ≤ M := (tv_nonneg _).trans (hU r hrU).1.1
  have hη (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  choose w hw hwψ using fun n : ℕ => exists_wave hψ (hη n)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * M) atTop (𝓝 0) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const M
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun n s => ∫ p, w n p * Real.cos ⟪p.1, p.2⟫ * signedFourier (X s) p.1 ∂(volume.prod volume))
    (f' := fun n s => ∫ p, w n p * Real.cos ⟪p.1, p.2⟫ * signedFourier (Y s) p.1 ∂(volume.prod volume)) (g' := fun s => ∫ᵛ x, ψ x ∂•Y s) hUo ?_ (.of_forall fun n s hs => ?_) (fun s hs => ?_) hrU
  · rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn s hs
    rw [dist_comm, Real.dist_eq]
    exact ((abs_wave_sub_le hψ (hw n) (hη n) (hwψ n) (hY s (hU s hs).2)).trans (mul_le_mul_of_nonneg_left (hU s hs).1.2 (hη n).le)).trans_lt hn
  · have hwc : Integrable (fun p : Space × Space => w n p * Real.cos ⟪p.1, p.2⟫) (volume.prod volume) :=
      (hw n).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
    have hm (μ : SignedMeasure Space) : AEStronglyMeasurable (fun p : Space × Space => signedFourier μ p.1) (volume.prod volume) :=
      ((continuous_signedFourier μ).comp continuous_fst).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun p => ‖w n p * Real.cos ⟪p.1, p.2⟫‖ * M) (hUo.mem_nhds hs) (.of_forall fun t => hwc.aestronglyMeasurable.mul (hm _))
      (hwc.mul_bdd (c := tv (X s)) (hm _) (.of_forall fun p => abs_signedFourier_le _ _)) (hwc.aestronglyMeasurable.mul (hm _)) (.of_forall fun p t ht => ?_) (hwc.norm.mul_const M)
      (.of_forall fun p t ht => (hd t (hU t ht).2 p.1).const_mul _)).2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((abs_signedFourier_le _ _).trans (hU t ht).1.2) (norm_nonneg _)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim)
    rw [Real.dist_eq]
    exact (abs_wave_sub_le hψ (hw n) (hη n) (hwψ n) (hX s (hU s hs).2)).trans (mul_le_mul_of_nonneg_left (hU s hs).1.1 (hη n).le)

end Phi44Eps.Proofs.CovFlow
