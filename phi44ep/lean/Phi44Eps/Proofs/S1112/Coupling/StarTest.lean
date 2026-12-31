module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S9.BackwardPath.Blend
import Phi44Eps.Proofs.S9.BackwardPath.HeatJet
import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The test functions of the equation on `ℝ³`

Paper `paper/phi44eps.tex`, line 3981. The drift on `ℝ³` is `α d_1 k * m_*(f)`, where `k` has no compact support and `m_*(f)` is known through the integrals `dW_*(f)[q]` for `q ∈ C_c²`. With
`k(y-y') = ∫ k^c(y) k^c(y') dc` and a function `ρ ≥ 0` in `C_c²` with integral one, `k(x-y) = ∫∫ k^w(x) q_{w,p}(y) dw dp`, where `q_{w,p}(y) = k^w(y) ρ(y-p)` is a constant times `e^{-|w-p|}` times a unit test at `p`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.KernelNorm

private noncomputable def bump : ContDiffBump (0 : Space) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A `C²` function `ρ ≥ 0` with support in the unit ball and integral one. -/
noncomputable def rho (z : Space) : ℝ := bump.normed volume z

theorem rho_nonneg (z : Space) : 0 ≤ rho z := bump.nonneg_normed z

theorem contDiff_rho : ContDiff ℝ 2 rho := bump.contDiff_normed

theorem continuous_rho : Continuous rho := contDiff_rho.continuous

theorem integral_rho : ∫ z, rho z = 1 := bump.integral_normed

theorem rho_eq_zero {z : Space} (h : 1 < ‖z‖) : rho z = 0 := by
  have h1 : z ∉ Function.support (bump.normed volume) := by
    rw [bump.support_normed_eq, Metric.mem_ball, dist_zero_right]
    exact not_lt.2 h.le
  simpa [rho] using h1

theorem hasCompactSupport_rho : HasCompactSupport rho := bump.hasCompactSupport_normed

theorem integrable_rho : Integrable rho := continuous_rho.integrable_of_hasCompactSupport hasCompactSupport_rho

/-- The test functions `q_{w,p}(z) = k^w(z) ρ(z-p)`. -/
@[expose] noncomputable def qt (w p z : Space) : ℝ := halfKernel w z * rho (z - p)

theorem qt_nonneg (w p z : Space) : 0 ≤ qt w p z := mul_nonneg (halfKernel_nonneg _ _) (rho_nonneg _)

theorem continuous_qt : Continuous fun x : (Space × Space) × Space => qt x.1.1 x.1.2 x.2 :=
  (continuous_halfKernel.comp (continuous_fst.fst.prodMk continuous_snd)).mul (continuous_rho.comp (continuous_snd.sub continuous_fst.snd))

theorem contDiff_qt (w p : Space) : ContDiff ℝ 2 (qt w p) :=
  (contDiff_halfKernel w).mul (contDiff_rho.comp (contDiff_id.sub contDiff_const))

theorem qt_eq_zero {w p z : Space} (h : 1 < ‖z - p‖) : qt w p z = 0 := by rw [qt, rho_eq_zero h, mul_zero]

theorem isCc_qt (w p : Space) : IsCc (qt w p) := by
  refine ⟨(contDiff_qt w p).continuous, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p 1) fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact not_lt.1 fun h => hz (qt_eq_zero h)

/-! ### The derivatives -/

private theorem halfKernel_eq (c z : Space) : halfKernel c z = spaceHeatKernel (√2)⁻¹ (z - c) := by
  have h : ((√2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [halfKernel, spaceHeatKernel, h]
  congr 2 <;> ring_nf

/-- The derivatives of `k^c`. -/
theorem exists_jet_halfKernel : ∃ A : ℝ, 0 < A ∧ ∀ (c z : Space) (k : ℕ), k ≤ 2 → ‖iteratedFDeriv ℝ k (halfKernel c) z‖ ≤ A * Real.exp (-‖z - c‖) := by
  have h2 : 0 < √2 := by positivity
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  refine ⟨√2 ^ 2 * (4 * Real.exp 5 * √2 ^ 3), by positivity, fun c z k hk => ?_⟩
  have e : halfKernel c = fun z => spaceHeatKernel (√2)⁻¹ (z - c) := funext (halfKernel_eq c)
  rw [e, iteratedFDeriv_comp_sub]
  refine (BackPath.jet_heat (inv_pos.2 h2) (z - c) hk).trans ?_
  rw [inv_inv, inv_pow, inv_inv, div_inv_eq_mul]
  have h3 : Real.exp (-(‖z - c‖ * √2)) ≤ Real.exp (-‖z - c‖) := Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_right (norm_nonneg _) h1))
  calc √2 ^ k * (4 * Real.exp 5 * √2 ^ 3 * Real.exp (-(‖z - c‖ * √2))) ≤ √2 ^ 2 * (4 * Real.exp 5 * √2 ^ 3 * Real.exp (-‖z - c‖)) := by gcongr
    _ = _ := by ring

private theorem exists_jet_rho : ∃ A : ℝ, 0 < A ∧ ∀ (z : Space) (k : ℕ), k ≤ 2 → ‖iteratedFDeriv ℝ k rho z‖ ≤ A := by
  have h (k : ℕ) (hk : k ≤ 2) : ∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ k rho z‖ ≤ A := by
    obtain ⟨A, hA⟩ := (hasCompactSupport_rho.iteratedFDeriv k).exists_bound_of_continuous (contDiff_rho.continuous_iteratedFDeriv (by exact_mod_cast hk))
    exact ⟨A, hA⟩
  obtain ⟨A0, h0⟩ := h 0 (by norm_num)
  obtain ⟨A1, h1⟩ := h 1 (by norm_num)
  obtain ⟨A2, h2⟩ := h 2 le_rfl
  refine ⟨1 + |A0| + |A1| + |A2|, by positivity, fun z k hk => ?_⟩
  have := le_abs_self A0
  have := le_abs_self A1
  have := le_abs_self A2
  interval_cases k
  · linarith [h0 z, abs_nonneg A1, abs_nonneg A2]
  · linarith [h1 z, abs_nonneg A0, abs_nonneg A2]
  · linarith [h2 z, abs_nonneg A0, abs_nonneg A1]

/-- The function `q_{w,p}` is `A e^{-|w-p|}` times a unit test at `p`. -/
theorem exists_qt_test : ∃ A : ℝ, 0 < A ∧ ∀ w p : Space, (∀ z, qt w p z ≤ A * Real.exp (-‖w - p‖)) ∧ IsLocalTest 1 p fun z => (A * Real.exp (-‖w - p‖))⁻¹ * qt w p z := by
  obtain ⟨A, hA, hh⟩ := exists_jet_halfKernel
  obtain ⟨A', hA', hr⟩ := exists_jet_rho
  refine ⟨4 * (A * Real.exp 1 * A'), by positivity, fun w p => ?_⟩
  set M := 4 * (A * Real.exp 1 * A') * Real.exp (-‖w - p‖) with hM
  have hM0 : 0 < M := by positivity
  have hj (k : ℕ) (hk : k ≤ 2) (z : Space) : ‖iteratedFDeriv ℝ k (qt w p) z‖ ≤ M := by
    by_cases hz : 1 < ‖z - p‖
    · have h0 : qt w p =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun z : Space => ‖z - p‖)).mem_nhds hz] with y hy using qt_eq_zero hy
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h0 k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact hM0.le
    · have h1 : Real.exp (-‖z - w‖) ≤ Real.exp 1 * Real.exp (-‖w - p‖) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := norm_sub_le_norm_sub_add_norm_sub w z p
        rw [norm_sub_rev w z] at this
        linarith [not_lt.1 hz]
      have h2 : ContDiff ℝ 2 fun z => rho (z - p) := contDiff_rho.comp (contDiff_id.sub contDiff_const)
      refine (norm_iteratedFDeriv_mul_le (contDiff_halfKernel w) h2 z (n := k) (by exact_mod_cast hk)).trans ?_
      have h3 (i : ℕ) (hi : i ∈ Finset.range (k + 1)) : (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (halfKernel w) z‖ * ‖iteratedFDeriv ℝ (k - i) (fun z => rho (z - p)) z‖ ≤
          (k.choose i : ℝ) * (A * (Real.exp 1 * Real.exp (-‖w - p‖)) * A') := by
        have hi' := Finset.mem_range.1 hi
        rw [iteratedFDeriv_comp_sub, mul_assoc]
        have h4 := (hh w z i (by omega)).trans (mul_le_mul_of_nonneg_left h1 hA.le)
        have h5 := hr (z - p) (k - i) (by omega)
        gcongr
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.sum_mul]
      have h6 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ≤ 4 := by
        have := Nat.sum_range_choose k
        have h7 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by exact_mod_cast this
        rw [h7]
        exact (pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)
      calc _ ≤ 4 * (A * (Real.exp 1 * Real.exp (-‖w - p‖)) * A') := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = M := by rw [hM]; ring
  refine ⟨fun z => ?_, contDiff_const.mul (contDiff_qt w p), fun z hz => by rw [qt_eq_zero hz, mul_zero], fun k hk i z => ?_⟩
  · have h := hj 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (qt_nonneg _ _ _)] at h
    exact h
  · refine (BackPath.abs_coordDeriv_le i _ z).trans ?_
    have e : (fun z => M⁻¹ * qt w p z) = M⁻¹ • qt w p := rfl
    rw [e, iteratedFDeriv_const_smul_apply ((contDiff_qt w p).of_le (by exact_mod_cast hk)).contDiffAt, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_le_iff₀ hM0, mul_one]
    exact hj k hk z

/-! ### The decomposition of the heat kernel -/

/-- `∫∫ k^w(x) q_{w,p}(y) dw dp = k(x-y)`. -/
theorem lintegral_halfKernel_qt (x y : Space) : ∫⁻ c : Space × Space, ENNReal.ofReal (halfKernel c.1 x * qt c.1 c.2 y) = ENNReal.ofReal (spaceHeatKernel 1 (x - y)) := by
  have hm : Measurable fun c : Space × Space => ENNReal.ofReal (halfKernel c.1 x * qt c.1 c.2 y) :=
    ((continuous_halfKernel.comp (continuous_fst.prodMk continuous_const)).mul (continuous_qt.comp (continuous_id.prodMk continuous_const))).measurable.ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have h1 (w : Space) : ∫⁻ p, ENNReal.ofReal (halfKernel w x * qt w p y) = ENNReal.ofReal (halfKernel w x * halfKernel w y) := by
    have e (p : Space) : ENNReal.ofReal (halfKernel w x * qt w p y) = ENNReal.ofReal (halfKernel w x * halfKernel w y) * ENNReal.ofReal (rho (y - p)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (halfKernel_nonneg _ _) (halfKernel_nonneg _ _)), qt, mul_assoc]
    have hr : Measurable fun p => ENNReal.ofReal (rho (y - p)) := (continuous_rho.comp (by fun_prop : Continuous fun p : Space => y - p)).measurable.ennreal_ofReal
    simp only [e]
    rw [lintegral_const_mul _ hr, lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (rho z)) y,
      ← ofReal_integral_eq_lintegral_ofReal integrable_rho (.of_forall rho_nonneg), integral_rho, ENNReal.ofReal_one, mul_one]
  simp only [h1]
  rw [← integral_halfKernel_mul, ofReal_integral_eq_lintegral_ofReal (integrable_halfKernel_mul x y) (.of_forall fun c => mul_nonneg (halfKernel_nonneg _ _) (halfKernel_nonneg _ _))]

theorem lintegral_heat : ∫⁻ z, ENNReal.ofReal (spaceHeatKernel 1 z) = 1 := by
  have h := Phi44Eps.Proofs.LocalLimit.probability_heatLaw.measure_univ
  rwa [heatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- `∫∫ k^w(x) (∫ q_{w,p}) dw dp = 1`. -/
theorem lintegral_halfKernel_mass (x : Space) :
    ∫⁻ c : Space × Space, ENNReal.ofReal (halfKernel c.1 x) * ∫⁻ y, ENNReal.ofReal (qt c.1 c.2 y) = 1 := by
  let f : Space × Space → Space → ℝ≥0∞ := fun c y => ENNReal.ofReal (halfKernel c.1 x * qt c.1 c.2 y)
  have h1 : Measurable (Function.uncurry f) := by
    have h : Continuous fun z : (Space × Space) × Space => halfKernel z.1.1 x * qt z.1.1 z.1.2 z.2 :=
      (continuous_halfKernel.comp (continuous_fst.fst.prodMk continuous_const)).mul continuous_qt
    exact h.measurable.ennreal_ofReal
  have h2 (c : Space × Space) : ENNReal.ofReal (halfKernel c.1 x) * ∫⁻ y, ENNReal.ofReal (qt c.1 c.2 y) = ∫⁻ y, f c y := by
    have h3 : Measurable fun y => ENNReal.ofReal (qt c.1 c.2 y) := (contDiff_qt _ _).continuous.measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ h3]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (halfKernel_nonneg _ _)).symm
  have h4 (y : Space) : ∫⁻ c, f c y = ENNReal.ofReal (spaceHeatKernel 1 (x - y)) := lintegral_halfKernel_qt x y
  rw [lintegral_congr h2, lintegral_lintegral_swap h1.aemeasurable, lintegral_congr h4, lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (spaceHeatKernel 1 z)) x, lintegral_heat]

end Phi44Eps.Proofs.ObsCoupling
