module

public import Phi44Eps.Statements.S8.GaussianCutoff
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Green.Inverse
import Phi44Eps.Proofs.Foundations.Green.Subordination
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Phi44Eps.Proofs.S8.Cutoff.Kernel
import Phi44Eps.Proofs.S8.Cutoff.Neumann
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The covariance `G_R⁰` as a function of `R`

The target is `gaussianCutoffKernel` (`paper/phi44eps.tex`, lines 2482, 2487, 2522, 2636). The symbol of `D_R` has the derivative `-α d_R e^{-R²s}/R` in `R`, so that of `G_R⁰` has the derivative
`R⁻¹ α d_R e^{-R²s}/(ω + D̂_R)²`, which is the symbol of `R⁻¹ α d_R G_R⁰ K_R G_R⁰`. As `R → ∞` the symbols of `G_R⁰` converge to `1/ω`, which bounds them and is integrable.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs

namespace Cutoff

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5)
include hε hε1

private theorem integrableOn_exp_mul_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ => Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)) (Ioi a) := by
  have hβ := (half_alphaExp_bounds hε hε1).1
  refine (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by linarith) ha).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg ht0.le _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
  refine mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr ?_)
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg ht0.le hs)

theorem cutMultiplier_nonneg {R : ℝ} (hR : 0 < R) (s : ℝ) : 0 ≤ cutMultiplier ε R s :=
  mul_nonneg (subordConst_pos hε hε1).le (setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ((by positivity : (0 : ℝ) < R ^ 2).trans ht).le _))

theorem cutMultiplier_le {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) : cutMultiplier ε R s ≤ cutMass ε R := by
  have hR2 : 0 < R ^ 2 := by positivity
  rw [← cutMultiplier_zero hε hR]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_exp_mul_rpow hε hε1 hR2 hs)
    (integrableOn_exp_mul_rpow hε hε1 hR2 le_rfl) measurableSet_Ioi fun t ht => ?_) (subordConst_pos hε hε1).le
  have ht0 : 0 < t := hR2.trans ht
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht0.le _)
  have := mul_nonneg ht0.le hs
  linarith

/-- The derivative of the symbol of `D_R` in `R`. -/
theorem hasDerivAt_cutMultiplier {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun r => cutMultiplier ε r s) (-(alphaExp ε * cutMass ε R * Real.exp (-(R ^ 2) * s)) / R) R := by
  have hβ := half_alphaExp_bounds hε hε1
  have hR2 : 0 < R ^ 2 := by positivity
  have hG : Real.Gamma (1 - alphaExp ε / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hc : ContinuousOn (fun t => Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)) (Ioi 0) := fun t ht =>
    (ContinuousAt.mul (by fun_prop) (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht)))).continuousWithinAt
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by simpa using hasDerivAt_pow 2 R
  have h := HasDerivAt.comp (h := fun r : ℝ => r ^ 2) R
    (Kernels.hasDerivAt_integral_Ioi hc (fun b hb => integrableOn_exp_mul_rpow hε hε1 hb hs) hR2) hsq
  refine (h.const_mul (subordConst ε)).congr_deriv ?_
  have hp : (R ^ 2) ^ (-1 - alphaExp ε / 2) = R ^ (-alphaExp ε) / R ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_sub hR]
    congr 1
    push_cast
    ring
  rw [hp, subordConst, cutMass]
  generalize Real.Gamma (1 - alphaExp ε / 2) = Γ at hG ⊢
  field_simp

private theorem hasDerivAt_inv_cutSymbol {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun r => (cutSymbol ε r s)⁻¹)
      (R⁻¹ * (alphaExp ε * cutMass ε R) * ((cutSymbol ε R s)⁻¹ * (Real.exp (-(R ^ 2) * s) * (cutSymbol ε R s)⁻¹))) R := by
  have h := ((hasDerivAt_cutMultiplier hε hε1 hR hs).const_add (s ^ (alphaExp ε / 2))).inv (cutSymbol_pos hε hε1 hR hs).ne'
  refine h.congr_deriv ?_
  change _ / cutSymbol ε R s ^ 2 = _
  have := (cutSymbol_pos hε hε1 hR hs).ne'
  field_simp

private theorem cutMass_anti {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') : cutMass ε r' ≤ cutMass ε r := by
  have hβ := half_alphaExp_bounds hε hε1
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hrr (by linarith)) (Real.Gamma_pos_of_pos (by linarith)).le

private theorem derivative_le {R r : ℝ} (hR : 0 < R) (hr : r ∈ Ioo (R / 2) (2 * R)) {s : ℝ} (hs : 0 ≤ s) :
    r⁻¹ * (alphaExp ε * cutMass ε r) * ((cutSymbol ε r s)⁻¹ * (Real.exp (-(r ^ 2) * s) * (cutSymbol ε r s)⁻¹)) ≤
      (R / 2)⁻¹ * (alphaExp ε * (cutMass ε (2 * R))⁻¹) := by
  have hα : 0 ≤ alphaExp ε := by linarith [half_alphaExp_bounds hε hε1]
  have hr0 : 0 < r := (half_pos hR).trans hr.1
  have hd := cutMass_pos hε hε1 hr0
  have hd2 := cutMass_pos hε hε1 (by positivity : 0 < 2 * R)
  have hQ := cutSymbol_pos hε hε1 hr0 hs
  have h1 : (cutSymbol ε r s)⁻¹ ≤ (cutMass ε r)⁻¹ := inv_anti₀ hd (cutMass_le_cutSymbol hε hε1 hr0 hs)
  have h2 : Real.exp (-(r ^ 2) * s) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have h3 : Real.exp (-(r ^ 2) * s) * (cutSymbol ε r s)⁻¹ ≤ (cutMass ε r)⁻¹ :=
    (mul_le_of_le_one_left (inv_pos.mpr hQ).le h2).trans h1
  have h4 : r⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (half_pos hR) hr.1.le
  have h5 : (cutMass ε r)⁻¹ ≤ (cutMass ε (2 * R))⁻¹ := inv_anti₀ hd2 (cutMass_anti hε hε1 hr0 hr.2.le)
  calc _ ≤ r⁻¹ * (alphaExp ε * cutMass ε r) * ((cutMass ε r)⁻¹ * (cutMass ε r)⁻¹) := by gcongr
    _ = r⁻¹ * (alphaExp ε * (cutMass ε r)⁻¹) := by field_simp
    _ ≤ _ := by gcongr

private theorem continuousOn_exp_div {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun s => Real.exp (-(R ^ 2) * s) * (cutSymbol ε R s)⁻¹) (Ici 0) :=
  ContinuousOn.mul (by fun_prop) (continuousOn_inv_cutSymbol hε hε1 hR)

/-- The derivative of `G_R⁰` in `R`, as a function of `-Δ`. -/
private theorem hasDerivAt_gaussianCutKernel {R : ℝ} (hR : 0 < R) (x : Site) :
    HasDerivAt (fun r => gaussianCutKernel ε r x) (R⁻¹ * (alphaExp ε * cutMass ε R *
      laplaceKernel (fun s => (cutSymbol ε R s)⁻¹ * (Real.exp (-(R ^ 2) * s) * (cutSymbol ε R s)⁻¹)) x)) R := by
  have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) :=
    isFiniteMeasure_restrict.mpr Fourier.isCompact_brillouinZone.measure_lt_top.ne
  have hF {r : ℝ} (hr : 0 < r) := integrableOn_mul_cos (integrableOn_comp_lapSymbol (continuousOn_inv_cutSymbol hε hε1 hr)) x
  have hF' := integrableOn_mul_cos (integrableOn_comp_lapSymbol
    ((continuousOn_inv_cutSymbol hε hε1 hR).mul (continuousOn_exp_div hε hε1 hR))) x
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Space).restrict brillouinZone) (x₀ := R)
    (s := Ioo (R / 2) (2 * R)) (F := fun r p => (cutSymbol ε r (lapSymbol p))⁻¹ * Real.cos (momentumDot p x))
    (F' := fun r p => r⁻¹ * (alphaExp ε * cutMass ε r) * ((cutSymbol ε r (lapSymbol p))⁻¹ *
      (Real.exp (-(r ^ 2) * lapSymbol p) * (cutSymbol ε r (lapSymbol p))⁻¹)) * Real.cos (momentumDot p x))
    (bound := fun _ => (R / 2)⁻¹ * (alphaExp ε * (cutMass ε (2 * R))⁻¹)) (Ioo_mem_nhds (by linarith) (by linarith))
    ((eventually_gt_nhds hR).mono fun r hr => (hF hr).aestronglyMeasurable) (hF hR)
    ((hF'.const_mul (R⁻¹ * (alphaExp ε * cutMass ε R))).aestronglyMeasurable.congr (.of_forall fun p => (mul_assoc _ _ _).symm))
    (.of_forall fun p r hr => by
      have hs := Fourier.lapSymbol_nonneg p
      have hr0 : 0 < r := (half_pos hR).trans hr.1
      have hQ := cutSymbol_pos hε hε1 hr0 hs
      have hd := cutMass_pos hε hε1 hr0
      have hα : 0 ≤ alphaExp ε := by linarith [half_alphaExp_bounds hε hε1]
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (derivative_le hε hε1 hR hr hs))
    (integrable_const _)
    (.of_forall fun p r hr => (hasDerivAt_inv_cutSymbol hε hε1 ((half_pos hR).trans hr.1) (Fourier.lapSymbol_nonneg p)).mul_const _)
  refine (h.2.const_mul ((2 * Real.pi)⁻¹ ^ 3)).congr_deriv ?_
  simp_rw [mul_assoc (R⁻¹ * (alphaExp ε * cutMass ε R))]
  rw [integral_const_mul, laplaceKernel]
  ring

/-- The kernel of `G_R⁰ K_R G_R⁰`. -/
private theorem hasSum_triple {R : ℝ} (hR : 0 < R) (x : Site) :
    HasSum (fun y : Site × Site => gaussianCutKernel ε R y.1 * smoothingKernel R y.2 * gaussianCutKernel ε R (x - y.1 - y.2))
      (laplaceKernel (fun s => (cutSymbol ε R s)⁻¹ * (Real.exp (-(R ^ 2) * s) * (cutSymbol ε R s)⁻¹)) x) := by
  have hG := hasSum_gaussianCutKernel hε hε1 hR
  have hG0 := gaussianCutKernel_nonneg hε hε1 hR
  have hK := Kernels.hasSum_heatKernel (sq_nonneg R)
  have hK0 := Kernels.heatKernel_nonneg (sq_nonneg R)
  have hs : Summable fun y : Site × Site =>
      gaussianCutKernel ε R y.1 * smoothingKernel R y.2 * gaussianCutKernel ε R (x - y.1 - y.2) := by
    refine ((hG.summable.mul_of_nonneg hK.summable hG0 hK0).mul_right (cutMass ε R)⁻¹).of_nonneg_of_le
      (fun y => mul_nonneg (mul_nonneg (hG0 _) (hK0 _)) (hG0 _)) fun y => ?_
    exact mul_le_mul_of_nonneg_left (le_hasSum hG _ fun z _ => hG0 z) (mul_nonneg (hG0 _) (hK0 _))
  have hin (z : Site) : HasSum (fun y => smoothingKernel R y * gaussianCutKernel ε R (z - y))
      (laplaceKernel (fun s => Real.exp (-(R ^ 2) * s) * (cutSymbol ε R s)⁻¹) z) := by
    have hc : ContinuousOn (fun s => Real.exp (-(R ^ 2) * s)) (Ici 0) := by fun_prop
    have h := hasSum_laplaceKernel_mul (continuousOn_inv_cutSymbol hε hε1 hR) hG.summable (integrableOn_comp_lapSymbol hc) z
    simp_rw [mul_comm (cutSymbol ε R _)⁻¹] at h
    exact h.congr_fun fun y => mul_comm _ _
  have hout := hasSum_laplaceKernel_mul (continuousOn_inv_cutSymbol hε hε1 hR) hG.summable
    (integrableOn_comp_lapSymbol (continuousOn_exp_div hε hε1 hR)) x
  rw [← (Equiv.subLeft x).hasSum_iff] at hout
  have h := hs.hasSum.prod_fiberwise fun y => ((hin (x - y)).mul_left (gaussianCutKernel ε R y)).congr_fun fun z => (mul_assoc _ _ _)
  rw [hout.unique (h.congr_fun fun y => by
    simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel, gaussianCutKernel_eq])]
  exact hs.hasSum

/-- `G_R⁰(x) → A⁻¹(x)`. -/
private theorem tendsto_gaussianCutKernel (x : Site) : Tendsto (fun R : ℝ => gaussianCutKernel ε R x) atTop (𝓝 (greenKernel ε x)) := by
  have hβ := half_alphaExp_bounds hε hε1
  have hmass : Tendsto (fun R : ℝ => cutMass ε R) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := alphaExp ε) (by linarith)).div_const (Real.Gamma (1 - alphaExp ε / 2))
    rwa [zero_div] at h
  refine (tendsto_integral_filter_of_dominated_convergence (fun p => (latticeSymbol ε p)⁻¹) ?_ ?_ (Green.integrableOn_inv_latticeSymbol hε (by linarith))
    ?_).const_mul _
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (integrableOn_mul_cos (integrableOn_comp_lapSymbol (continuousOn_inv_cutSymbol hε hε1 hR)) x).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [Green.ae_lapSymbol_pos] with p hp
    have hQ := cutSymbol_pos hε hε1 hR hp.le
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    refine (Real.norm_of_nonneg (inv_pos.mpr hQ).le).trans_le ?_
    exact inv_anti₀ (Real.rpow_pos_of_pos hp _) (le_add_of_nonneg_right (cutMultiplier_nonneg hε hε1 hR _))
  · filter_upwards [Green.ae_lapSymbol_pos] with p hp
    have hD : Tendsto (fun R => cutMultiplier ε R (lapSymbol p)) atTop (𝓝 0) :=
      squeeze_zero' ((eventually_gt_atTop 0).mono fun R hR => cutMultiplier_nonneg hε hε1 hR _)
        ((eventually_gt_atTop 0).mono fun R hR => cutMultiplier_le hε hε1 hR hp.le) hmass
    have h := (hD.const_add (lapSymbol p ^ (alphaExp ε / 2))).inv₀ (by rw [add_zero]; exact (Real.rpow_pos_of_pos hp _).ne')
    rw [add_zero] at h
    exact h.mul_const _

end

end Cutoff

open Cutoff

/-- **The covariance `G_R⁰`** (`Phi44Eps.GaussianCutoffKernel.Stmt`, lines 2482, 2487, 2522, 2636). -/
theorem gaussianCutoffKernel : Phi44Eps.GaussianCutoffKernel.Stmt := by
  intro ε hε hε1
  refine ⟨fun R hR => ⟨gaussianCutKernel_nonneg hε hε1 hR, hasSum_gaussianCutKernel hε hε1 hR,
    fun p => (hasSum_gaussianCutKernel_mul_cos hε hε1 hR p).tsum_eq, Green.summable_kineticKernel hε (by linarith),
    fun x => (hasSum_symbolKernel_mul_gaussianCutKernel hε hε1 hR x).tsum_eq, fun x => ?_⟩, tendsto_gaussianCutKernel hε hε1⟩
  have h := hasSum_triple hε hε1 hR x
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  exact hasDerivAt_gaussianCutKernel hε hε1 hR x

end Phi44Eps.Proofs
