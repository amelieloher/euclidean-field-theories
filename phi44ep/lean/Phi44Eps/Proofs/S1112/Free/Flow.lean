module

public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.Free.Fourier
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S1112.Free.Times
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The flow of the free field in the cutoff

The target is `freeCutoffFieldFlow` (`paper/phi44eps.tex`, e.ampl.freeflow, lines 4312–4315). The difference of the transforms at two cutoffs has a Gaussian factor, so it is integrable, and
for `x ≠ 0` the difference of the two densities is its inverse Fourier transform (`density_sub`). This formula is differentiated in the cutoff, and it gives the limit `r → ∞`.
-/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs

namespace FreeField

/-- The Gaussian factor can be removed from an integrable transform. -/
private theorem tendsto_gauss_factor {D : Space → ℝ} (hD : Integrable D) (x : Space) :
    Tendsto (fun s : ℝ => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * D q * Real.cos ⟪q, x⟫) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, D q * Real.cos ⟪q, x⟫)) := by
  refine (tendsto_integral_filter_of_dominated_convergence (fun q => ‖D q‖) ?_ ?_ hD.norm (.of_forall fun q => ?_)).const_mul _
  · exact .of_forall fun s => ((Continuous.aestronglyMeasurable (by fun_prop)).mul hD.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))
  · refine eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => .of_forall fun q => ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · have h : Continuous fun s : ℝ => Real.exp (-(s * ‖q‖ ^ 2)) * D q * Real.cos ⟪q, x⟫ := by fun_prop
    have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h1

/-- Two regularised inverse transforms whose symbols have an integrable difference. -/
private theorem sub_eq_of_tendsto {A B : Space → ℝ} {a b : ℝ} {x : Space} (hA : ∀ s : ℝ, 0 < s → Integrable fun q : Space => Real.exp (-(s * ‖q‖ ^ 2)) * A q)
    (hB : ∀ s : ℝ, 0 < s → Integrable fun q : Space => Real.exp (-(s * ‖q‖ ^ 2)) * B q)
    (ha : Tendsto (fun s : ℝ => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * A q * Real.cos ⟪q, x⟫) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun s : ℝ => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * B q * Real.cos ⟪q, x⟫) (𝓝[>] 0) (𝓝 b))
    (hD : Integrable fun q => A q - B q) : a - b = (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, (A q - B q) * Real.cos ⟪q, x⟫ := by
  refine tendsto_nhds_unique (ha.sub hb) ((tendsto_gauss_factor hD x).congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_))
  have hcos {f : Space → ℝ} (hf : Integrable f) : Integrable fun q => f q * Real.cos ⟪q, x⟫ :=
    hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  beta_reduce
  rw [← mul_sub, ← integral_sub (hcos (hA s hs)) (hcos (hB s hs))]
  congr 2
  funext q
  ring

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
include hε hε1

private theorem integrable_sub_of_le {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') : Integrable fun q => freeCutFourier ε r' q - freeCutFourier ε r q := by
  have hr' : 0 < r' := hr.trans_le hrr
  refine (integrable_gauss_freeCutFourier hε hε1 hr' (s := r ^ 2) (by positivity)).mono'
    ((aestronglyMeasurable_freeCutFourier hε hε1 hr').sub (aestronglyMeasurable_freeCutFourier hε hε1 hr)) (.of_forall fun q => ?_)
  obtain ⟨h1, h2⟩ := freeCutFourier_sub_bounds hε hε1 hr hrr q
  rwa [Real.norm_of_nonneg h1]

private theorem integrable_sub {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') : Integrable fun q => freeCutFourier ε r' q - freeCutFourier ε r q := by
  rcases le_total r r' with h | h
  · exact integrable_sub_of_le hε hε1 hr h
  · exact (integrable_sub_of_le hε hε1 hr' h).neg.congr (.of_forall fun q => neg_sub _ _)

/-- The difference of the densities at two cutoffs. -/
private theorem density_sub {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {x : Space} (hx : x ≠ 0) : freeCutDensity ε r' x - freeCutDensity ε r x =
    (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, (freeCutFourier ε r' q - freeCutFourier ε r q) * Real.cos ⟪q, x⟫ := by
  obtain ⟨ν, -, -, -, -, h⟩ := exists_mixture hε hε1 hr
  obtain ⟨ν', -, -, -, -, h'⟩ := exists_mixture hε hε1 hr'
  rw [(h x hx).2, (h' x hx).2]
  exact sub_eq_of_tendsto (fun s hs => integrable_gauss_freeCutFourier hε hε1 hr' hs) (fun s hs => integrable_gauss_freeCutFourier hε hε1 hr hs)
    (h' x hx).1 (h x hx).1 (integrable_sub hε hε1 hr hr')

private theorem derivative_bound {R r : ℝ} (hR : 0 < R) (hr : r ∈ Ioo (R / 2) (2 * R)) (q : Space) :
    ‖r⁻¹ * (cutDensityFourier ε r q * freeCutFourier ε r q ^ 2)‖ ≤ (R / 2)⁻¹ * (alphaExp ε * (cutMass ε (2 * R))⁻¹) * Real.exp (-((R / 2) ^ 2 * ‖q‖ ^ 2)) := by
  have hr0 : 0 < r := (half_pos hR).trans hr.1
  have hα : 0 < alphaExp ε := by linarith [half_alpha_ge hε]
  have hd := cutMass_pos hε1 hr0
  have hd2 := cutMass_pos hε1 (by positivity : 0 < 2 * R)
  have hF := freeCutFourier_pos hε hε1 hr0 q
  have hle := freeCutFourier_le hε hε1 hr0 q
  have h1 : r⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (half_pos hR) hr.1.le
  have h2 : (cutMass ε r)⁻¹ ≤ (cutMass ε (2 * R))⁻¹ :=
    inv_anti₀ hd2 (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr0 hr.2.le (by linarith)) (gamma_pos hε1).le)
  have h3 : Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) ≤ Real.exp (-((R / 2) ^ 2 * ‖q‖ ^ 2)) := by
    have := hr.1.le
    gcongr
  have hnn : 0 ≤ r⁻¹ * (cutDensityFourier ε r q * freeCutFourier ε r q ^ 2) := by unfold cutDensityFourier; positivity
  rw [Real.norm_of_nonneg hnn, cutDensityFourier]
  calc _ ≤ r⁻¹ * (alphaExp ε * cutMass ε r * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * (cutMass ε r)⁻¹ ^ 2) := by gcongr
    _ = r⁻¹ * (alphaExp ε * (cutMass ε r)⁻¹) * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

/-- The flow of the density. -/
theorem hasDerivAt_freeCutDensity {R : ℝ} (hR : 0 < R) {x : Space} (hx : x ≠ 0) :
    HasDerivAt (fun r => freeCutDensity ε r x) (R⁻¹ * freeCutIncrement ε R x) R := by
  have hcos : AEStronglyMeasurable (fun q : Space => Real.cos ⟪q, x⟫) volume := Continuous.aestronglyMeasurable (by fun_prop)
  have hmF {r : ℝ} (hr : 0 < r) := aestronglyMeasurable_freeCutFourier hε hε1 hr
  have hmQ : AEStronglyMeasurable (cutDensityFourier ε R) volume := by unfold cutDensityFourier; exact Continuous.aestronglyMeasurable (by fun_prop)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Space)) (x₀ := R) (s := Ioo (R / 2) (2 * R))
    (F := fun r q => (freeCutFourier ε r q - freeCutFourier ε R q) * Real.cos ⟪q, x⟫)
    (F' := fun r q => r⁻¹ * (cutDensityFourier ε r q * freeCutFourier ε r q ^ 2) * Real.cos ⟪q, x⟫)
    (bound := fun q => (R / 2)⁻¹ * (alphaExp ε * (cutMass ε (2 * R))⁻¹) * Real.exp (-((R / 2) ^ 2 * ‖q‖ ^ 2)))
    (Ioo_mem_nhds (by linarith) (by linarith))
    ((eventually_gt_nhds hR).mono fun r hr => ((hmF hr).sub (hmF hR)).mul hcos)
    (by simp)
    (((hmQ.mul ((hmF hR).pow 2)).const_mul R⁻¹).mul hcos)
    (.of_forall fun q r hr => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (derivative_bound hε hε1 hR hr q))
    ((integrable_gauss (by positivity)).const_mul _)
    (.of_forall fun q r hr => ((hasDerivAt_freeCutFourier hε hε1 ((half_pos hR).trans hr.1) q).sub_const _).mul_const _)
  refine (((h.2.const_mul ((2 * Real.pi)⁻¹ ^ 3)).const_add (freeCutDensity ε R x)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [freeCutIncrement_eq hε hε1 hR]
    simp_rw [mul_assoc R⁻¹]
    rw [integral_const_mul]
    ring
  · filter_upwards [eventually_gt_nhds hR] with r hr
    rw [← density_sub hε hε1 hR hr hx]
    ring

theorem monotoneOn_freeCutDensity {x : Space} (hx : x ≠ 0) : MonotoneOn (fun r => freeCutDensity ε r x) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun r hr => (hasDerivAt_freeCutDensity hε hε1 hr hx).continuousAt.continuousWithinAt)
    (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Ioi] at hr
    exact (hasDerivAt_freeCutDensity hε hε1 hr hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hr
    rw [(hasDerivAt_freeCutDensity hε hε1 hr hx).deriv]
    exact mul_nonneg (inv_pos.2 hr).le (freeCutIncrement_pos hε hε1 hr x).le

/-- `𝒢_r(x) → 𝒢(x)` as `r → ∞`. -/
theorem tendsto_freeCutDensity_atTop {x : Space} (hx : x ≠ 0) : Tendsto (fun r => freeCutDensity ε r x) atTop (𝓝 (rieszKernel ε x)) := by
  have hT := isTimes_rieszTimes hε hε1
  have hF : ∀ᵐ q : Space, mixFourier (rieszTimes ε) q = (‖q‖ ^ alphaExp ε)⁻¹ := ae_ne_zero.mono fun q hq => mixFourier_rieszTimes hε hq
  have hb : Integrable fun q : Space => Real.exp (-(1 ^ 2 * ‖q‖ ^ 2)) * mixFourier (rieszTimes ε) q := integrable_mixFourier hT (by norm_num)
  have hle {r : ℝ} (hr : 1 ≤ r) {q : Space} (hq : q ≠ 0) :
      ‖freeCutFourier ε r q - freeCutFourier ε 1 q‖ ≤ Real.exp (-(1 ^ 2 * ‖q‖ ^ 2)) * (‖q‖ ^ alphaExp ε)⁻¹ := by
    obtain ⟨h1, h2⟩ := freeCutFourier_sub_bounds hε hε1 one_pos hr q
    rw [Real.norm_of_nonneg h1]
    exact h2.trans (mul_le_mul_of_nonneg_left (freeCutFourier_le_rpow hε hε1 (one_pos.trans_le hr) hq) (Real.exp_pos _).le)
  have hD : Integrable fun q => mixFourier (rieszTimes ε) q - freeCutFourier ε 1 q := by
    have hm : AEStronglyMeasurable (mixFourier (rieszTimes ε)) volume := by
      have h1 : AEStronglyMeasurable (fun q : Space => Real.exp (1 ^ 2 * ‖q‖ ^ 2)) volume := Continuous.aestronglyMeasurable (by fun_prop)
      refine (h1.mul hb.aestronglyMeasurable).congr (.of_forall fun q => ?_)
      change Real.exp (1 ^ 2 * ‖q‖ ^ 2) * (Real.exp (-(1 ^ 2 * ‖q‖ ^ 2)) * _) = _
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    refine hb.mono' (hm.sub (aestronglyMeasurable_freeCutFourier hε hε1 one_pos)) ?_
    filter_upwards [hF, ae_ne_zero] with q h1 hq
    rw [h1]
    exact le_of_tendsto ((tendsto_freeCutFourier hε hε1 hq).sub_const _).norm ((eventually_ge_atTop 1).mono fun r hr => hle hr hq)
  obtain ⟨ν, -, -, -, -, h⟩ := exists_mixture hε hε1 one_pos
  have hR : Tendsto (fun s : ℝ => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * mixFourier (rieszTimes ε) q * Real.cos ⟪q, x⟫) (𝓝[>] 0)
      (𝓝 (mix (rieszTimes ε) x)) :=
    (tendsto_mix hT hx).congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => (integral_mixFourier hT hs x).symm)
  have hdiff := sub_eq_of_tendsto (fun s hs => integrable_mixFourier hT hs) (fun s hs => integrable_gauss_freeCutFourier hε hε1 one_pos hs) hR (h x hx).1 hD
  rw [mix_rieszTimes hε hε1 hx, ← (h x hx).2] at hdiff
  have hlim : Tendsto (fun r => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, (freeCutFourier ε r q - freeCutFourier ε 1 q) * Real.cos ⟪q, x⟫) atTop
      (𝓝 ((2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, (mixFourier (rieszTimes ε) q - freeCutFourier ε 1 q) * Real.cos ⟪q, x⟫)) := by
    refine (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_).const_mul _
    · exact (eventually_ge_atTop 1).mono fun r hr => ((aestronglyMeasurable_freeCutFourier hε hε1 (one_pos.trans_le hr)).sub
        (aestronglyMeasurable_freeCutFourier hε hε1 one_pos)).mul (Continuous.aestronglyMeasurable (by fun_prop))
    · refine (eventually_ge_atTop 1).mono fun r hr => ?_
      filter_upwards [hF, ae_ne_zero] with q h1 hq
      rw [norm_mul, h1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hle hr hq)
    · filter_upwards [hF, ae_ne_zero] with q h1 hq
      rw [h1]
      exact ((tendsto_freeCutFourier hε hε1 hq).sub_const _).mul_const _
  rw [← hdiff] at hlim
  have h2 := hlim.const_add (freeCutDensity ε 1 x)
  rw [add_sub_cancel] at h2
  refine h2.congr' ((eventually_ge_atTop 1).mono fun r hr => ?_)
  rw [← density_sub hε hε1 one_pos (one_pos.trans_le hr) hx]
  ring

theorem tendsto_freeCutDensity_zero {x : Space} (hx : x ≠ 0) : Tendsto (fun r => freeCutDensity ε r x) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_inv_cutMass_zero hε).const_mul (2 * (Real.pi * ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)))
  rw [mul_zero] at h
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun r hr => freeCutDensity_nonneg hε hε1 hr hx) (eventually_mem_nhdsWithin.mono fun r hr => ?_) h
  obtain ⟨ν, hf, hpos, hmass, -, h'⟩ := exists_mixture hε hε1 hr
  rw [(h' x hx).2, ← hmass]
  exact mix_le hpos hx

end

end FreeField

open FreeField

/-- **The flow of `𝒢_r`** (`Phi44Eps.FreeCutoffField.partFlow.Stmt`, e.ampl.freeflow, lines 4312–4315). -/
theorem freeCutoffFieldFlow : Phi44Eps.FreeCutoffField.partFlow.Stmt := fun _ hε hε1 =>
  ⟨fun _ hr => ⟨hasDerivAt_freeCutFourier hε hε1 hr, freeCutIncrement_pos hε hε1 hr, continuous_freeCutIncrement hε hε1 hr,
    fun _ hx => hasDerivAt_freeCutDensity hε hε1 hr hx⟩,
    fun _ hx => ⟨monotoneOn_freeCutDensity hε hε1 hx, tendsto_freeCutDensity_atTop hε hε1 hx, tendsto_freeCutDensity_zero hε hε1 hx⟩⟩

end Phi44Eps.Proofs
