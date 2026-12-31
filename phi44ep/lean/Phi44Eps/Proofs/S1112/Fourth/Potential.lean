module

public import Phi44Eps.Defs.P1a.Scaling
import Phi44Eps.Proofs.Foundations.Riesz.Fourier
import Phi44Eps.Proofs.S1112.Covariance.Radial
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The potentials `(-Δ)^{-α/2} q` near `α = 3/2`

Paper `paper/phi44eps.tex`, lines 4254–4256. For `q ∈ C_c(ℝ³)` and small `ε ≥ 0` the potential `𝒢 * q` is at most `K (1+|x|)^{-7/5}`, with a constant `K` that does not depend on `ε` (the paper has the exponent `3/2` at
`ε = 0`; `7/5 ≤ 3 - α` serves for all `ε ≤ 1/5`, and `4 · 7/5 > 3`). So the integral of a product of four potentials converges as `ε ↓ 0`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingFour

/-- `((-Δ)^{-α/2} q)(x)`; for `ε = 0` this is `rieszPotential q`. -/
@[expose] noncomputable def potential (ε : ℝ) (q : Space → ℝ) (x : Space) : ℝ := ∫ y, rieszKernel ε (x - y) * q y

variable {ε A M : ℝ} {q : Space → ℝ}

private noncomputable def kernelConst (ε : ℝ) : ℝ := Real.Gamma ((3 - alphaExp ε) / 2) / (2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (alphaExp ε / 2))

private theorem continuousAt_kernelConst : ContinuousAt kernelConst 0 := by
  have ha : Continuous alphaExp := by unfold alphaExp; fun_prop
  have h0 : alphaExp 0 = 3 / 2 := by unfold alphaExp; norm_num
  have hG {f : ℝ → ℝ} (hf : Continuous f) (hf0 : 0 < f 0) : ContinuousAt (fun ε => Real.Gamma (f ε)) 0 := by
    have h1 : ContinuousAt Real.Gamma (f 0) := (Real.differentiableAt_Gamma fun m h => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
    exact ContinuousAt.comp (f := f) h1 hf.continuousAt
  have h2 : Continuous fun ε => (2 : ℝ) ^ alphaExp ε := continuous_const.rpow ha fun _ => Or.inl two_ne_zero
  refine (hG (f := fun ε => (3 - alphaExp ε) / 2) (by fun_prop) (by rw [h0]; norm_num)).div
    ((h2.continuousAt.mul continuousAt_const).mul (hG (f := fun ε => alphaExp ε / 2) (by fun_prop) (by rw [h0]; norm_num))) ?_
  have h3 : 0 < Real.Gamma (alphaExp 0 / 2) := Real.Gamma_pos_of_pos (by rw [h0]; norm_num)
  positivity

private theorem exists_kernelConst_le : ∃ κ ε₁ : ℝ, 0 ≤ κ ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 5 ∧ ∀ ε ∈ Set.Icc 0 ε₁, |kernelConst ε| ≤ κ := by
  have h := continuousAt_kernelConst.abs.eventually (eventually_le_nhds (show |kernelConst 0| < |kernelConst 0| + 1 by linarith))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨|kernelConst 0| + 1, min (δ / 2) (1 / 5), by positivity, by positivity, min_le_right _ _, fun ε hε => h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
  exact (hε.2.trans (min_le_left _ _)).trans_lt (by linarith)

/-- The part of the kernel near the origin, at `α = 3/2`. -/
private noncomputable def core : Space → ℝ := (Metric.ball (0 : Space) 1).indicator fun u => ‖u‖ ^ ((3 / 2 : ℝ) - 3)

private theorem core_nonneg (u : Space) : 0 ≤ core u := Set.indicator_nonneg (fun _ _ => by positivity) u

private theorem integrable_core : Integrable core := (LimitCov.integrableOn_radial (by norm_num) 1).integrable_indicator Metric.isOpen_ball.measurableSet

private noncomputable def weightConst (A : ℝ) : ℝ := (1 + A) ^ (7 / 5 : ℝ) * 2 ^ (7 / 5 : ℝ)

private theorem kernel_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hA : 0 ≤ A) {x u : Space} (h : ‖x - u‖ ≤ A) :
    ‖u‖ ^ (alphaExp ε - 3) ≤ (1 + ‖x‖) ^ (-(7 / 5) : ℝ) * (weightConst A * (core u + 1)) := by
  have ha : -(3 / 2) ≤ alphaExp ε - 3 ∧ alphaExp ε - 3 ≤ -(7 / 5) := by
    unfold alphaExp
    constructor <;> linarith [hε.1, hε.2]
  have hu := norm_nonneg u
  have hx := norm_nonneg x
  have hc := core_nonneg u
  -- the weight at `x` against the weight at `u`
  have h1 : (1 + ‖u‖) ^ (-(7 / 5) : ℝ) ≤ (1 + ‖x‖) ^ (-(7 / 5) : ℝ) * (1 + A) ^ (7 / 5 : ℝ) := by
    have h2 : 1 + ‖x‖ ≤ (1 + A) * (1 + ‖u‖) := by
      have h3 : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by simpa using norm_add_le (x - u) u
      nlinarith [mul_nonneg hA hu]
    have h4 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖) h2 (by norm_num : (-(7 / 5) : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ 1 + A)] at h4
    rwa [inv_mul_le_iff₀ (by positivity), mul_comm ((1 + A) ^ (7 / 5 : ℝ))] at h4
  have h5 : ‖u‖ ^ (alphaExp ε - 3) ≤ (1 + ‖u‖) ^ (-(7 / 5) : ℝ) * (2 ^ (7 / 5 : ℝ) * (core u + 1)) := by
    have e2 : (2 : ℝ) ^ (-(7 / 5) : ℝ) * 2 ^ (7 / 5 : ℝ) = 1 := by rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    rcases lt_or_ge ‖u‖ 1 with h6 | h6
    · have h7 : 1 ≤ (1 + ‖u‖) ^ (-(7 / 5) : ℝ) * 2 ^ (7 / 5 : ℝ) := by
        rw [← e2]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)) (by positivity)
      have h8 : ‖u‖ ^ (alphaExp ε - 3) ≤ core u := by
        rw [core, Set.indicator_of_mem (by simpa using h6)]
        rcases hu.eq_or_lt with h9 | h9
        · rw [← h9, Real.zero_rpow (by linarith [ha.2])]
          positivity
        · exact Real.rpow_le_rpow_of_exponent_ge h9 h6.le (by linarith [ha.1])
      calc _ ≤ 1 * (core u + 1) := by linarith
        _ ≤ (1 + ‖u‖) ^ (-(7 / 5) : ℝ) * 2 ^ (7 / 5 : ℝ) * (core u + 1) := mul_le_mul_of_nonneg_right h7 (by linarith)
        _ = _ := mul_assoc _ _ _
    · have h7 : ‖u‖ ^ (-(7 / 5) : ℝ) ≤ (1 + ‖u‖) ^ (-(7 / 5) : ℝ) * 2 ^ (7 / 5 : ℝ) := by
        have h8 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖u‖) (by linarith : 1 + ‖u‖ ≤ 2 * ‖u‖) (by norm_num : (-(7 / 5) : ℝ) ≤ 0)
        rw [Real.mul_rpow two_pos.le hu] at h8
        calc _ = 2 ^ (-(7 / 5) : ℝ) * 2 ^ (7 / 5 : ℝ) * ‖u‖ ^ (-(7 / 5) : ℝ) := by rw [e2, one_mul]
          _ = 2 ^ (-(7 / 5) : ℝ) * ‖u‖ ^ (-(7 / 5) : ℝ) * 2 ^ (7 / 5 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h8 (by positivity)
      calc _ ≤ ‖u‖ ^ (-(7 / 5) : ℝ) := Real.rpow_le_rpow_of_exponent_le h6 ha.2
        _ ≤ _ := h7
        _ ≤ (1 + ‖u‖) ^ (-(7 / 5) : ℝ) * 2 ^ (7 / 5 : ℝ) * (core u + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = _ := mul_assoc _ _ _
  calc _ ≤ _ := h5
    _ ≤ (1 + ‖x‖) ^ (-(7 / 5) : ℝ) * (1 + A) ^ (7 / 5 : ℝ) * (2 ^ (7 / 5 : ℝ) * (core u + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by rw [weightConst]; ring

theorem potential_eq (ε : ℝ) (q : Space → ℝ) (x : Space) : potential ε q x = ∫ u, rieszKernel ε u * q (x - u) := by
  have h := integral_sub_left_eq_self (fun u => rieszKernel ε u * q (x - u)) (volume : Measure Space) x
  simp only [sub_sub_cancel] at h
  exact h

theorem measurable_rieszKernel (ε : ℝ) : Measurable (rieszKernel ε) := (measurable_norm.pow_const _).const_mul _

/-- One integrable function dominates the integrands of the potentials at `x` for all small `ε`, and its integral is `K (1+|x|)^{-7/5}`. -/
private theorem exists_majorant (hq : IsCc q) : ∃ K ε₁ : ℝ, 0 ≤ K ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 5 ∧ ∀ x : Space, ∃ D : Space → ℝ, Integrable D ∧ ∫ u, D u = K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ) ∧
    ∀ ε ∈ Set.Icc 0 ε₁, ∀ u, ‖rieszKernel ε u * q (x - u)‖ ≤ D u := by
  obtain ⟨κ, ε₁, hκ, hε₁, hε₁', H⟩ := exists_kernelConst_le
  obtain ⟨r, hr⟩ := hq.2.isCompact.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hq.1.bounded_above_of_compact_support hq.2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hW : 0 ≤ weightConst (max r 0) := by unfold weightConst; positivity
  have hqi : Integrable q := hq.1.integrable_of_hasCompactSupport hq.2
  have hI1 : 0 ≤ ∫ u, core u := integral_nonneg core_nonneg
  have hI2 : 0 ≤ ∫ u, |q u| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨κ * (weightConst (max r 0) * (M * (∫ u, core u) + ∫ u, |q u|)), ε₁, by positivity, hε₁, hε₁', fun x => ?_⟩
  have hi : Integrable fun u => M * core u + |q (x - u)| := (integrable_core.const_mul M).add (hqi.abs.comp_sub_left x)
  refine ⟨fun u => κ * ((1 + ‖x‖) ^ (-(7 / 5) : ℝ) * (weightConst (max r 0) * (M * core u + |q (x - u)|))), ((hi.const_mul _).const_mul _).const_mul _, ?_, fun ε hε u => ?_⟩
  · rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add (integrable_core.const_mul M) (hqi.abs.comp_sub_left x), integral_const_mul,
      integral_sub_left_eq_self (fun u => |q u|) (volume : Measure Space) x]
    ring
  · have hc := core_nonneg u
    by_cases h : ‖x - u‖ ≤ max r 0
    · have h1 := kernel_le ⟨hε.1, hε.2.trans hε₁'⟩ (le_max_right r 0) h
      have h2 : |q (x - u)| ≤ M := hM _
      have e : ‖rieszKernel ε u * q (x - u)‖ = |kernelConst ε| * (‖u‖ ^ (alphaExp ε - 3) * |q (x - u)|) := by
        have h3 : 0 ≤ ‖u‖ ^ (alphaExp ε - 3) := by positivity
        rw [Real.norm_eq_abs, abs_mul, show rieszKernel ε u = kernelConst ε * ‖u‖ ^ (alphaExp ε - 3) from rfl, abs_mul, abs_of_nonneg h3, mul_assoc]
      rw [e]
      refine mul_le_mul (H ε hε) ?_ (by positivity) hκ
      refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hW) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h2 hc]
    · have h0 : q (x - u) = 0 := image_eq_zero_of_notMem_tsupport fun h' => h ((hr _ h').trans (le_max_left _ _))
      rw [h0, mul_zero, norm_zero]
      positivity

private theorem measurable_integrand (hq : IsCc q) (ε : ℝ) (x : Space) : AEStronglyMeasurable fun u => rieszKernel ε u * q (x - u) :=
  ((measurable_rieszKernel ε).mul (hq.1.measurable.comp (by fun_prop))).aestronglyMeasurable

theorem exists_potential_le (hq : IsCc q) : ∃ K ε₁ : ℝ, 0 ≤ K ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 5 ∧ ∀ ε ∈ Set.Icc 0 ε₁, ∀ x : Space,
    Integrable (fun y => rieszKernel ε (x - y) * q y) ∧ |potential ε q x| ≤ K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ) := by
  obtain ⟨K, ε₁, hK, hε₁, hε₁', H⟩ := exists_majorant hq
  refine ⟨K, ε₁, hK, hε₁, hε₁', fun ε hε x => ?_⟩
  obtain ⟨D, h1, h2, h3⟩ := H x
  have hi : Integrable fun u => rieszKernel ε u * q (x - u) := h1.mono' (measurable_integrand hq ε x) (ae_of_all _ (h3 ε hε))
  refine ⟨by simpa only [sub_sub_cancel] using hi.comp_sub_left x, ?_⟩
  rw [potential_eq, ← h2]
  exact norm_integral_le_of_norm_le h1 (ae_of_all _ (h3 ε hε))

/-- The potentials converge as `ε ↓ 0`. -/
theorem tendsto_potential (hq : IsCc q) (x : Space) : Tendsto (fun ε => potential ε q x) (𝓝[>] 0) (𝓝 (potential 0 q x)) := by
  obtain ⟨K, ε₁, -, hε₁, -, H⟩ := exists_majorant hq
  obtain ⟨D, h1, -, h3⟩ := H x
  simp only [potential_eq]
  refine tendsto_integral_filter_of_dominated_convergence D (Eventually.of_forall fun ε => measurable_integrand hq ε x) ?_ h1 ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    exact ae_of_all _ (h3 ε ⟨hε.1.le, hε.2.le⟩)
  · have h0 : ∀ᵐ u : Space, u ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with u hu
    have h4 : ContinuousAt (fun ε => kernelConst ε * ‖u‖ ^ (alphaExp ε - 3)) 0 := by
      refine continuousAt_kernelConst.mul (ContinuousAt.rpow continuousAt_const ?_ (Or.inl (norm_ne_zero_iff.2 hu)))
      unfold alphaExp
      fun_prop
    exact ((h4.tendsto.mono_left nhdsWithin_le_nhds).mul_const _)

private theorem locallyIntegrable_kernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : LocallyIntegrable (rieszKernel ε) := by
  refine locallyIntegrable_iff.2 fun k hk => ?_
  obtain ⟨r, hr⟩ := hk.isBounded.subset_ball (0 : Space)
  have h : IntegrableOn (fun v : Space => ‖v‖ ^ (alphaExp ε - 3)) (Metric.ball 0 r) := LimitCov.integrableOn_radial (by unfold alphaExp; linarith [hε.1]) r
  exact (h.mono_set hr).const_mul _

/-- The integral that defines the potential converges absolutely. -/
theorem integrable_potential (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hq : IsCc q) (x : Space) : Integrable fun y => rieszKernel ε (x - y) * q y := by
  have hc : HasCompactSupport fun u => q (x - u) := hq.2.comp_homeomorph (Homeomorph.subLeft x)
  have h : Integrable fun u => rieszKernel ε u * q (x - u) := (locallyIntegrable_kernel hε).integrable_smul_right_of_hasCompactSupport (hq.1.comp (by fun_prop)) hc
  simpa only [sub_sub_cancel] using h.comp_sub_left x

theorem continuous_potential (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hq : IsCc q) : Continuous (potential ε q) := by
  have hl := locallyIntegrable_kernel hε
  have h := hq.2.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hl hq.1
  convert h using 1
  funext x
  rw [potential_eq]
  rfl

/-- The form of `𝒢` as an integral of a potential. -/
theorem rieszForm_eq_potential (h0 : 0 ≤ ε) (h1 : ε < 1) {w : Space → ℝ} (hw : IsCc w) (hq : IsCc q) : rieszForm ε w q = ∫ x, w x * potential ε q x := by
  have hi := (rieszKernelFourier ε h0 h1 w q hw hq).1
  rw [rieszForm, Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at hi)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mul_assoc, integral_const_mul, potential]

/-- The function `(1+|x|)^{-28/5}` is integrable. -/
theorem integrable_weight (K : ℝ) : Integrable fun x : Space => (K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ)) ^ 4 := by
  have h := (integrable_one_add_norm (E := Space) (μ := volume) (r := 28 / 5) (by rw [finrank_euclideanSpace]; norm_num)).const_mul (K ^ 4)
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_pow, ← Real.rpow_natCast ((1 + ‖x‖) ^ (-(7 / 5) : ℝ)) 4, ← Real.rpow_mul (by positivity)]
  norm_num

end Phi44Eps.Proofs.ScalingFour
