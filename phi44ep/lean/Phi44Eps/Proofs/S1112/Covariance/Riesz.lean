module

public import Phi44Eps.Proofs.S1112.Covariance.Density
import Phi44Eps.Proofs.Foundations.Riesz.Fourier
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S10.LocalLimit.Green
import Mathlib.MeasureTheory.Group.Prod

/-!
# The kernel `𝒢` and the lattice Green function

Paper `paper/phi44eps.tex`, lines 3865–3868 and 3893–3899.

* `rieszForm_eq`: `∬ f(x)𝒢(x-y)q(y) dx dy = κ ∫ |z|^{α-3} (corr f q)(z) dz`, where `𝒢(x) = κ|x|^{α-3}`.
* `exists_rieszConst_ge`: `κ ≥ c` with an absolute constant, from `A⁻¹(x) ≥ c|x|^{α-3}` and (e.scal.riesz).
* `convergesCc_green`: the measures of the weights `A⁻¹` converge to `𝒢 dx`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

/-- `κ` with `𝒢(x) = κ|x|^{α-3}`. -/
@[expose] noncomputable def rieszConst (ε : ℝ) : ℝ := Real.Gamma ((3 - alphaExp ε) / 2) / (2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (alphaExp ε / 2))

theorem rieszKernel_eq (ε : ℝ) (x : Space) : rieszKernel ε x = rieszConst ε * ‖x‖ ^ (alphaExp ε - 3) := rfl

variable {ε : ℝ} {f q : Space → ℝ}

/-- Fubini's theorem for the form of `𝒢` (line 3888). -/
theorem rieszForm_eq (h0 : 0 ≤ ε) (h1 : ε < 1) (hf : IsCc f) (hq : IsCc q) :
    Integrable (fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) ∧ rieszForm ε f q = rieszConst ε * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * corr f q z := by
  have hi := (rieszKernelFourier ε h0 h1 f q hf hq).1
  refine ⟨hi, ?_⟩
  have hm : MeasurePreserving (MeasurableEquiv.shearAddRight Space) ((volume : Measure Space).prod volume) ((volume : Measure Space).prod volume) := measurePreserving_prod_add volume volume
  have hi' : Integrable (fun p : Space × Space => f p.1 * rieszKernel ε (p.1 - (p.1 + p.2)) * q (p.1 + p.2)) ((volume : Measure Space).prod volume) :=
    (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  have e1 : rieszForm ε f q = ∫ p : Space × Space, f p.1 * rieszKernel ε (p.1 - (p.1 + p.2)) * q (p.1 + p.2) ∂(volume : Measure Space).prod volume :=
    (hm.integral_comp (MeasurableEquiv.measurableEmbedding _) fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2).symm
  rw [e1, integral_prod_symm _ hi', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [rieszKernel_eq, sub_add_cancel_left, norm_neg]
  rw [corr, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun a => by simp only; ring)

private theorem alpha_bounds (h0 : 0 ≤ ε) (h1 : ε < 1) : 0 < alphaExp ε ∧ alphaExp ε < 3 := by
  unfold alphaExp
  constructor <;> linarith

/-- (e.scal.riesz) for the sums against a test function. -/
theorem tendsto_green (h0 : 0 ≤ ε) (h1 : ε < 1) {F : Space → ℝ} {M A : ℝ} (hF : IsWeightFn F M A) :
    Tendsto (fun R : ℝ => R ^ (-alphaExp ε) * ∑' x : Site, greenKernel ε x * F (scaledSite R x)) atTop (𝓝 (rieszConst ε * ∫ v : Space, ‖v‖ ^ (alphaExp ε - 3) * F v)) := by
  obtain ⟨C, hC⟩ := greenKernelAsymptotics
  obtain ⟨a0, a3⟩ := alpha_bounds h0 h1
  exact tendsto_asymptotic a0 a3 hF fun x hx => hC ε h0 h1 x hx

theorem convergesCc_green (h0 : 0 ≤ ε) (h1 : ε < 1) (hG : ∀ x, 0 ≤ greenKernel ε x) {ψ : Space → ℝ} (hψ : IsCc ψ) :
    Tendsto (fun R => ∫ z, ψ z ∂latticeCov ε R (greenKernel ε)) atTop (𝓝 (rieszConst ε * ∫ v : Space, ‖v‖ ^ (alphaExp ε - 3) * ψ v)) := by
  obtain ⟨M, A, hF⟩ := isWeightFn_of_isCc hψ
  refine (tendsto_green h0 h1 hF).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (integral_latticeCov ε hR hG hψ).symm

theorem tendsto_green_ball (h0 : 0 ≤ ε) (h1 : ε < 1) :
    Tendsto (fun R : ℝ => R ^ (-alphaExp ε) * ∑ x ∈ siteBall R, greenKernel ε x) atTop (𝓝 (rieszConst ε * ballMass (alphaExp ε))) := by
  refine (tendsto_green h0 h1 (isWeightFn_ball zero_le_one)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [sum_siteBall hR]

/-- `κ ≥ c > 0`, with an absolute constant. -/
theorem exists_rieszConst_ge : ∃ c : ℝ, 0 < c ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), c ≤ rieszConst ε := by
  obtain ⟨c, hc, C, H⟩ := kineticKernelBounds
  refine ⟨c, hc, fun ε hε => ?_⟩
  have h1 : ε < 1 := by linarith [hε.2]
  obtain ⟨a0, a3⟩ := alpha_bounds hε.1 h1
  have l1 := (tendsto_radial a0 a3 (isWeightFn_ball zero_le_one)).const_mul c
  have l2 := tendsto_green hε.1 h1 (isWeightFn_ball zero_le_one)
  have h2 : c * ballMass (alphaExp ε) ≤ rieszConst ε * ballMass (alphaExp ε) := by
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [mul_left_comm, ← tsum_mul_left, ← sum_siteBall hR]
    simp only [← mul_assoc]
    rw [← sum_siteBall hR]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (Real.rpow_nonneg hR.le _)
    rcases eq_or_ne x 0 with rfl | hx
    · rw [siteNorm_zero, Real.zero_rpow (by linarith), mul_zero]
      exact hc.le.trans (H ε hε).2.2.2.1
    · exact ((H ε hε).1 x hx).2.2.1
  exact le_of_mul_le_mul_right h2 (ballMass_pos a0 a3)

end Phi44Eps.Proofs.LimitCov
