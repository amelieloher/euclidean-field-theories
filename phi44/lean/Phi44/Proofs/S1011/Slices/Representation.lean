module

public import Phi44.Statements.S1011.PoissonSlices
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Phi44.Proofs.S1011.Slices.Gram
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# From bounded Hankel moments to the Poisson formula

Riemann–Lebesgue removes the endpoint atoms of the representing measure.
The Poisson kernel has Fourier coefficients `r^|k|`, so Fourier uniqueness
identifies the mixture with the original slice (paper, lines 3167–3169).
-/

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace Phi44.Proofs.Poisson

theorem poisson_denom_eq (r t : ℝ) :
    (1 - r) ^ 2 + r * (2 - 2 * Real.cos t) = (1 - r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 := by
  linear_combination (-r ^ 2) * sin_sq_add_cos_sq t

theorem poisson_denom_nonneg (r t : ℝ) : 0 ≤ (1 - r) ^ 2 + r * (2 - 2 * Real.cos t) := by
  rw [poisson_denom_eq]
  positivity

theorem poisson_denom_pos {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    0 < (1 - r) ^ 2 + r * (2 - 2 * Real.cos t) := by
  rw [poisson_denom_eq]
  have h1 : |r * Real.cos t| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one t)) hr
  have h2 : 0 < 1 - r * Real.cos t := by linarith [le_abs_self (r * Real.cos t)]
  positivity

theorem poissonKernel_nonneg {r : ℝ} (hr : |r| ≤ 1) (t : ℝ) : 0 ≤ poissonSliceKernel r t := by
  refine div_nonneg ?_ (poisson_denom_nonneg r t)
  have : r ^ 2 ≤ 1 := by nlinarith [abs_nonneg r, sq_abs r]
  linarith

theorem continuous_poissonKernel {r : ℝ} (hr : |r| < 1) : Continuous (poissonSliceKernel r) := by
  unfold poissonSliceKernel
  exact continuous_const.div (by fun_prop) fun t => (poisson_denom_pos hr t).ne'

/-- The geometric series of the Poisson kernel: `P_r(t) = ∑_{k ∈ ℤ} r^{|k|} e^{ikt}`. -/
theorem hasSum_poissonKernel {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    HasSum (fun k : ℤ => (r : ℂ) ^ k.natAbs * Complex.exp (Complex.I * k * t))
      (poissonSliceKernel r t : ℂ) := by
  set a := Complex.exp (Complex.I * t)
  set b := Complex.exp (-(Complex.I * t))
  have hab : a * b = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : 2 * Complex.cos (t : ℂ) = a + b := by
    rw [Complex.cos]
    simp only [a, b]
    ring_nf
  have hna : ‖a‖ = 1 := by rw [Complex.norm_exp]; simp
  have hnb : ‖b‖ = 1 := by rw [Complex.norm_exp]; simp
  set z := (r : ℂ) * a
  set w := (r : ℂ) * b
  have hz : ‖z‖ < 1 := by rw [norm_mul, hna, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hr
  have hw : ‖w‖ < 1 := by rw [norm_mul, hnb, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hr
  have h1 : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
  have h2 : HasSum (fun n : ℕ => w ^ (n + 1)) (w * (1 - w)⁻¹) := by
    have := (hasSum_geometric_of_norm_lt_one hw).mul_left w
    simpa [pow_succ'] using this
  let f : ℤ → ℂ := fun k => (r : ℂ) ^ k.natAbs * Complex.exp (Complex.I * k * t)
  have h1' : HasSum (fun n : ℕ => f n) (1 - z)⁻¹ := by
    convert h1 using 1
    funext n
    simp only [f, z, a]
    rw [mul_pow, ← Complex.exp_nat_mul]
    simp only [Int.natAbs_natCast, Int.cast_natCast]
    congr 2
    ring
  have h2' : HasSum (fun n : ℕ => f (-(n + 1))) (w * (1 - w)⁻¹) := by
    convert h2 using 1
    funext n
    simp only [f, w, b]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have e : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [e]
    congr 2
    push_cast
    ring
  have hsum := h1'.of_nat_of_neg_add_one h2'
  convert hsum using 1
  have hz1 : 1 - z ≠ 0 := fun h => by
    have : z = 1 := by linear_combination -h
    rw [this, norm_one] at hz
    exact lt_irrefl _ hz
  have hw1 : 1 - w ≠ 0 := fun h => by
    have : w = 1 := by linear_combination -h
    rw [this, norm_one] at hw
    exact lt_irrefl _ hw
  have hden : (1 - z) * (1 - w) = (((1 - r) ^ 2 + r * (2 - 2 * Real.cos t) : ℝ) : ℂ) := by
    push_cast
    simp only [z, w]
    linear_combination (r : ℂ) ^ 2 * hab + (r : ℂ) * hcos
  have hnum : (1 - w) + w * (1 - z) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [z, w]
    linear_combination (-(r : ℂ) ^ 2) * hab
  rw [poissonSliceKernel, Complex.ofReal_div, ← hden, ← hnum]
  field_simp

/-- `∫_{-π}^{π} e^{imt} dt = 2π` if `m = 0` and `0` otherwise. -/
theorem integral_exp_int_mul (m : ℤ) :
    ∫ t in (-π)..π, Complex.exp (Complex.I * m * t) = if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : Complex.I * m ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * π) = Complex.exp (Complex.I * m * (-π : ℝ)) := by
      have h2 : Complex.I * m * π = Complex.I * m * (-π : ℝ) + m * (2 * π * Complex.I) := by
        push_cast
        ring
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

/-- The Fourier coefficients of the Poisson kernel: `∫_{-π}^{π} e^{ilt} P_r(t) dt = 2π r^{|l|}`
for `|r| < 1`. -/
theorem integral_exp_mul_poissonKernel {r : ℝ} (hr : |r| < 1) (l : ℤ) :
    ∫ t in (-π)..π, Complex.exp (Complex.I * l * t) * (poissonSliceKernel r t : ℂ) =
      2 * π * (r : ℂ) ^ l.natAbs := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  let F : ℤ → ℝ → ℂ := fun k t =>
    Complex.exp (Complex.I * l * t) * ((r : ℂ) ^ k.natAbs * Complex.exp (Complex.I * k * t))
  have hnorm : ∀ k t, ‖F k t‖ = |r| ^ k.natAbs := by
    intro k t
    simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp
  have hsumm : Summable fun k : ℤ => |r| ^ k.natAbs := by
    have hg := summable_geometric_of_lt_one (abs_nonneg r) hr
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · simpa using hg
    · exact (hg.mul_right |r|).congr fun n => by
        rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ]
  have hS := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := π) (F := F) (f := fun t => Complex.exp (Complex.I * l * t) *
      (poissonSliceKernel r t : ℂ)) (fun k _ => |r| ^ k.natAbs)
    (fun k => (by fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t _ => (hnorm k t).le) (ae_of_all _ fun t _ => hsumm)
    intervalIntegrable_const
    (ae_of_all _ fun t _ => (hasSum_poissonKernel hr t).mul_left _)
  have hterm : ∀ k : ℤ, ∫ t in (-π)..π, F k t =
      if k = -l then 2 * π * (r : ℂ) ^ l.natAbs else 0 := by
    intro k
    have e : ∀ t : ℝ, F k t = (r : ℂ) ^ k.natAbs * Complex.exp (Complex.I * ((l + k : ℤ) : ℂ) * t) := by
      intro t
      simp only [F]
      rw [mul_left_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul]
    by_cases hk : k = -l
    · subst hk
      simp only [add_neg_cancel, ite_true, Int.natAbs_neg]
      ring
    · have : l + k ≠ 0 := fun h => hk (by omega)
      simp [hk, this]
  have hS' : HasSum (fun k : ℤ => ∫ t in (-π)..π, F k t) (2 * π * (r : ℂ) ^ l.natAbs) := by
    simp_rw [hterm]
    exact hasSum_ite_eq (-l) _
  exact hS.unique hS'

private instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The functional `ψ ↦ ∫_{-π}^{π} ψ(t) G(t) dt` on continuous functions on the circle. -/
private def circlePairing (G : ℝ → ℂ) (hG : IntervalIntegrable G volume (-π) π) :
    C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ t in (-π)..π, ψ t * G t
      map_add' := fun ψ φ => by
        have h1 : IntervalIntegrable (fun t : ℝ => ψ t * G t) volume (-π) π :=
          hG.continuousOn_mul (ψ.continuous.comp (AddCircle.continuous_mk' _)).continuousOn
        have h2 : IntervalIntegrable (fun t : ℝ => φ t * G t) volume (-π) π :=
          hG.continuousOn_mul (φ.continuous.comp (AddCircle.continuous_mk' _)).continuousOn
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp [add_mul]
      map_smul' := fun c ψ => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp [mul_assoc] }
    (∫ t in (-π)..π, ‖G t‖) fun ψ => by
      have hπ : -π ≤ π := by linarith [pi_pos]
      change ‖∫ t in (-π)..π, ψ t * G t‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le hπ (g := fun t => ‖ψ‖ * ‖G t‖)
        (ae_of_all _ fun t _ => ?_) (hG.norm.const_mul _)).trans (le_of_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm _) (norm_nonneg _)
      · rw [intervalIntegral.integral_const_mul, mul_comm]

private theorem circlePairing_apply (G : ℝ → ℂ) (hG : IntervalIntegrable G volume (-π) π)
    (ψ : C(AddCircle (2 * π), ℂ)) :
    circlePairing G hG ψ = ∫ t in (-π)..π, ψ t * G t := rfl

/-- **Fourier uniqueness.** An integrable function on `[-π, π]` all of whose Fourier coefficients
vanish is zero almost everywhere on `(-π, π)`. -/
theorem ae_eq_zero_of_fourier_eq_zero (G : ℝ → ℂ) (hG : IntervalIntegrable G volume (-π) π)
    (hc : ∀ l : ℤ, ∫ t in (-π)..π, Complex.exp (Complex.I * l * t) * G t = 0) :
    ∀ᵐ t ∂volume, t ∈ Ioo (-π) π → G t = 0 := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  let Λ := circlePairing G hG
  -- `Λ` vanishes on the characters, hence on the closure of their span, which is everything
  have hchar : ∀ n : ℤ, Λ (fourier n) = 0 := by
    intro n
    rw [circlePairing_apply]
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) (hc n)
    simp only [fourier_coe_apply]
    congr 2
    field_simp
    push_cast
    ring
  have hspan : Submodule.span ℂ (range (@fourier (2 * π))) ≤ LinearMap.ker (Λ : _ →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hchar n
  have hall : ∀ ψ, Λ ψ = 0 := by
    intro ψ
    have hcl := (span_fourier_closure_eq_top (T := 2 * π)).symm ▸ Submodule.mem_top (x := ψ)
    have hker : (Submodule.span ℂ (range (@fourier (2 * π)))).topologicalClosure ≤
        LinearMap.ker (Λ : _ →ₗ[ℂ] ℂ) :=
      Submodule.topologicalClosure_minimal _ hspan (ContinuousLinearMap.isClosed_ker Λ)
    exact hker hcl
  -- test functions supported in `(-π, π)`
  have hloc : LocallyIntegrableOn G (Ioo (-π) π) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp hG).locallyIntegrableOn.mono_set
      Ioo_subset_Ioc_self
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg _ hsupp => ?_
  have hgc : Continuous g := hg.continuous
  have hga : g (-π) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hsupp h
    simp at this
  have hgb : g (-π + 2 * π) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hsupp h
    simp only [mem_Ioo] at this
    linarith [this.2]
  let φ : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIco (2 * π) (-π) (fun t => (g t : ℂ)),
      AddCircle.liftIco_continuous (by simp [hga, hgb])
        (Complex.continuous_ofReal.comp hgc).continuousOn⟩
  have h0 := hall φ
  rw [circlePairing_apply] at h0
  -- the integral over `ℝ` reduces to `[-π, π]`
  have hout : ∀ t, t ∉ Ioc (-π) π → g t • G t = 0 := by
    intro t ht
    by_cases h : t ∈ tsupport g
    · exact absurd (Ioo_subset_Ioc_self (hsupp h)) ht
    · simp [image_eq_zero_of_notMem_tsupport h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← intervalIntegral.integral_of_le hπ,
    ← h0]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hπ] at ht
  have hφ : φ t = (g t : ℂ) := by
    rcases ht.2.lt_or_eq with hlt | heq
    · exact AddCircle.liftIco_coe_apply (f := fun t => (g t : ℂ)) ⟨ht.1, by linarith⟩
    · have e : ((t : ℝ) : AddCircle (2 * π)) = ((-π : ℝ) : AddCircle (2 * π)) := by
        rw [heq, ← AddCircle.coe_add_period (2 * π) (-π)]
        congr 1
        ring
      have hgt : g t = 0 := by rw [heq]; simpa [show -π + 2 * π = π by ring] using hgb
      change AddCircle.liftIco (2 * π) (-π) (fun t => (g t : ℂ)) (t : AddCircle (2 * π)) = _
      rw [e, AddCircle.liftIco_coe_apply (f := fun t => (g t : ℂ))
        ⟨le_rfl, by linarith [pi_pos]⟩, hga, hgt]
  rw [hφ, Complex.real_smul]

/-- The Fourier coefficient `h_l = ∫_{-π}^{π} e^{ilt} F(t) dt/(2π)` of a slice `F`
(paper, line 3155). -/
@[expose] public def sliceCoeff (F : ℝ → ℝ) (l : ℤ) : ℂ :=
  ((2 * π)⁻¹ : ℂ) * ∫ t in (-π)..π, Complex.exp (Complex.I * l * t) * F t

/-- `|h_l| ≤ h_0` for a nonnegative slice. -/
theorem norm_sliceCoeff_le (F : ℝ → ℝ) (hF0 : ∀ᵐ t ∂volume, t ∈ Ioc (-π) π → 0 ≤ F t) (l : ℤ) :
    ‖sliceCoeff F l‖ ≤ (sliceCoeff F 0).re := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  have h0 : sliceCoeff F 0 = (((2 * π)⁻¹ * ∫ t in (-π)..π, F t : ℝ) : ℂ) := by
    simp only [sliceCoeff, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [intervalIntegral.integral_ofReal]
    push_cast
    ring
  rw [h0, Complex.ofReal_re, sliceCoeff, norm_mul]
  have hn : ‖((2 * π)⁻¹ : ℂ)‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos pi_pos]
  rw [hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm hπ).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hπ]
  filter_upwards [hF0] with t ht hmem
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht hmem)]
  simp

/-- **Riemann–Lebesgue** for the slice coefficients: `h_l → 0`. -/
theorem tendsto_sliceCoeff (F : ℝ → ℝ) :
    Tendsto (fun l : ℕ => sliceCoeff F l) atTop (𝓝 0) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  let f : ℝ → ℂ := (Ioc (-π) π).indicator fun t => (F t : ℂ)
  have hRL := Real.tendsto_integral_exp_smul_cocompact f
  have hw : Tendsto (fun l : ℕ => -((l : ℝ) / (2 * π))) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.mono_right ?_ le_sup_left
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  have h := (hRL.comp hw).const_mul ((2 * π)⁻¹ : ℂ)
  rw [mul_zero] at h
  refine h.congr fun l => ?_
  simp only [Function.comp_apply, sliceCoeff]
  congr 1
  rw [intervalIntegral.integral_of_le hπ, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ Ioc (-π) π
  · simp only [f, Set.indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 1
    congr 1
    push_cast
    field_simp
  · simp [f, Set.indicator_of_notMem hv]

/-- A finite measure carried by `[-1, 1]` whose even moments tend to zero has no atoms at `±1`. -/
theorem atoms_eq_zero_of_moments {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Icc (-1) 1)ᶜ = 0) {m : ℕ → ℝ} (hm : ∀ l, ∫ r, r ^ (2 * l) ∂ν = m l)
    (hlim : Tendsto m atTop (𝓝 0)) : ν {1} = 0 ∧ ν {-1} = 0 := by
  have hae : ∀ᵐ r ∂ν, r ∈ Icc (-1 : ℝ) 1 := ae_iff.mpr hsupp
  set S : Set ℝ := {r | r ^ 2 = 1}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hconv : Tendsto (fun l : ℕ => ∫ r, r ^ (2 * l) ∂ν) atTop
      (𝓝 (∫ r, S.indicator (fun _ => (1 : ℝ)) r ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun l => (continuous_pow _).aestronglyMeasurable) (integrable_const _) (fun l => ?_) ?_
    · filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg r) (abs_le.mpr hr)
    · filter_upwards [hae] with r hr
      simp_rw [pow_mul]
      have h2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      rcases h2.lt_or_eq with hlt | heq
      · have hr' : r ∉ S := fun h => hlt.ne h
        rw [Set.indicator_of_notMem hr']
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hlt
      · have hr' : r ∈ S := heq
        rw [Set.indicator_of_mem hr', heq]
        simp
  have hzero : ∫ r, S.indicator (fun _ => (1 : ℝ)) r ∂ν = 0 := by
    refine tendsto_nhds_unique hconv ?_
    simpa only [hm] using hlim
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one,
    measureReal_eq_zero_iff (measure_ne_top _ _)] at hzero
  exact ⟨measure_mono_null (fun r (hr : r = 1) => by simp [S, hr]) hzero,
    measure_mono_null (fun r (hr : r = -1) => by simp [S, hr]) hzero⟩

/-- The Poisson kernel is jointly measurable. -/
theorem measurable_poissonKernel_uncurry :
    Measurable fun p : ℝ × ℝ => poissonSliceKernel p.2 p.1 := by
  unfold poissonSliceKernel
  fun_prop

/-- `∫_{-π}^{π} P_r(t) dt = 2π` for `|r| < 1`. -/
theorem setIntegral_poissonKernel {r : ℝ} (hr : |r| < 1) :
    ∫ t in Ioc (-π) π, poissonSliceKernel r t = 2 * π := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  have h := integral_exp_mul_poissonKernel hr 0
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, Int.natAbs_zero,
    pow_zero, mul_one, intervalIntegral.integral_ofReal] at h
  rw [← intervalIntegral.integral_of_le hπ]
  exact_mod_cast h

/-- Represent an integrable nonnegative slice on its fundamental interval
from positivity of the Hankel forms (paper, lines 3155 and 3167–3169). -/
public theorem representation_on_interval (F : ℝ → ℝ)
    (hFi : IntervalIntegrable F volume (-π) π)
    (hF0 : ∀ᵐ t ∂volume, t ∈ Ioc (-π) π → 0 ≤ F t)
    (hreal : ∀ l : ℤ, (sliceCoeff F l).im = 0)
    (heven : ∀ l : ℤ, sliceCoeff F (-l) = sliceCoeff F l)
    (hHankel : ∀ M : ℕ,
      (Matrix.of fun i j : Fin M => (sliceCoeff F (((i : ℕ) + j : ℕ) : ℤ)).re).PosSemidef)
    {onRight : Prop}
    (hshift : onRight → ∀ M : ℕ,
      (Matrix.of fun i j : Fin M => (sliceCoeff F (((i : ℕ) + j + 1 : ℕ) : ℤ)).re).PosSemidef) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν (Ioo (-1 : ℝ) 1)ᶜ = 0 ∧
      (onRight → ν (Iio 0) = 0) ∧
      ∀ᵐ t ∂volume, t ∈ Ioo (-π) π →
        Integrable (fun r => poissonSliceKernel r t) ν ∧ F t = ∫ r, poissonSliceKernel r t ∂ν := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  obtain ⟨ν, hfin, hsupp, hmom, hax⟩ :=
    exists_moment_measure (fun n => (sliceCoeff F n).re)
      (fun n => (Complex.abs_re_le_norm _).trans (norm_sliceCoeff_le F hF0 n)) hHankel
  let : IsFiniteMeasure ν := hfin
  have hH (l : ℕ) : ((sliceCoeff F l).re : ℂ) = sliceCoeff F l :=
    Complex.ext (by simp) (by simpa using (hreal l).symm)
  have hevenLimit : Tendsto (fun n : ℕ => (sliceCoeff F ((2 * n : ℕ) : ℤ)).re) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp
      ((tendsto_sliceCoeff F).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
    simpa [Function.comp_def] using h
  obtain ⟨h1, hm1⟩ := atoms_eq_zero_of_moments hsupp (fun l => hmom (2 * l)) hevenLimit
  -- `ν`-almost every `r` has `|r| < 1`
  have hlt : ∀ᵐ r ∂ν, |r| < 1 := by
    refine ae_iff.mpr (measure_mono_null (fun r (hr : ¬ |r| < 1) => ?_)
      (measure_union_null (measure_union_null hsupp h1) hm1))
    by_cases hmem : r ∈ Icc (-1 : ℝ) 1
    · have h' : |r| = 1 := le_antisymm (abs_le.mpr hmem) (not_lt.mp hr)
      rcases abs_eq (zero_le_one) |>.mp h' with e | e
      · exact Or.inl (Or.inr e)
      · exact Or.inr e
    · exact Or.inl (Or.inl hmem)
  refine ⟨ν, hfin, ?_, fun h => hax (hshift h), ?_⟩
  · have hae : ∀ᵐ r ∂ν, r ∈ Ioo (-1 : ℝ) 1 := hlt.mono fun r hr => abs_lt.mp hr
    exact ae_iff.mp hae
  let μ := volume.restrict (Ioc (-π) π)
  let P : ℝ × ℝ → ℝ := fun p => poissonSliceKernel p.2 p.1
  have hPm : Measurable P := measurable_poissonKernel_uncurry
  have hPint : Integrable P (μ.prod ν) := by
    rw [integrable_prod_iff' hPm.aestronglyMeasurable]
    constructor
    · filter_upwards [hlt] with r hr
      exact (continuous_poissonKernel hr).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine (integrable_const (2 * π)).congr ?_
      filter_upwards [hlt] with r hr
      rw [← setIntegral_poissonKernel hr]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      exact (abs_of_nonneg (poissonKernel_nonneg hr.le t)).symm
  let K : ℝ → ℝ := fun t => ∫ r, poissonSliceKernel r t ∂ν
  have hKii : IntervalIntegrable K volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mpr hPint.integral_prod_left
  -- the Fourier coefficients of the mixture
  have hcoefK : ∀ l : ℤ, ∫ t in (-π)..π, Complex.exp (Complex.I * l * t) * (K t : ℂ) =
      2 * π * ((sliceCoeff F l.natAbs).re : ℂ) := by
    intro l
    have hmeas : Measurable fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * l * p.1) * (poissonSliceKernel p.2 p.1 : ℂ) := by
      have := Complex.measurable_ofReal.comp hPm
      fun_prop
    have hint : Integrable (Function.uncurry fun (t : ℝ) (r : ℝ) =>
        Complex.exp (Complex.I * l * t) * (poissonSliceKernel r t : ℂ)) (μ.prod ν) := by
      refine hPint.norm.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, norm_mul, Complex.norm_exp, Complex.norm_real]
      simp [P]
    rw [intervalIntegral.integral_of_le hπ]
    have e1 : ∀ t : ℝ, Complex.exp (Complex.I * l * t) * (K t : ℂ) =
        ∫ r, Complex.exp (Complex.I * l * t) * (poissonSliceKernel r t : ℂ) ∂ν := by
      intro t
      rw [integral_const_mul, integral_complex_ofReal]
    simp_rw [e1]
    rw [integral_integral_swap hint]
    have e2 : ∀ᵐ r ∂ν, ∫ t in Ioc (-π) π, Complex.exp (Complex.I * l * ((t : ℝ) : ℂ)) *
        (poissonSliceKernel r t : ℂ) = 2 * π * ((r ^ l.natAbs : ℝ) : ℂ) := by
      filter_upwards [hlt] with r hr
      rw [← intervalIntegral.integral_of_le hπ, integral_exp_mul_poissonKernel hr l,
        Complex.ofReal_pow]
    rw [integral_congr_ae e2, integral_const_mul, integral_complex_ofReal, hmom]
  -- the Fourier coefficients of the slice
  have hcoefF : ∀ l : ℤ, ∫ t in (-π)..π, Complex.exp (Complex.I * l * t) * (F t : ℂ) =
      2 * π * ((sliceCoeff F l.natAbs).re : ℂ) := by
    intro l
    have h2 : sliceCoeff F l = ((sliceCoeff F l.natAbs).re : ℂ) := by
      rw [hH]
      rcases Int.natAbs_eq l with e | e
      · rw [← e]
      · rw [e, heven, Int.natAbs_neg, Int.natAbs_natCast]
    have h3 : ∫ t in (-π)..π, Complex.exp (Complex.I * l * t) * (F t : ℂ) =
        2 * π * sliceCoeff F l := by
      rw [sliceCoeff, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * π) ≠ 0)),
        one_mul]
    rw [h3, h2]
  -- Fourier uniqueness
  have hFc : IntervalIntegrable (fun t => (F t : ℂ)) volume (-π) π := ⟨hFi.1.ofReal, hFi.2.ofReal⟩
  have hKc : IntervalIntegrable (fun t => (K t : ℂ)) volume (-π) π := ⟨hKii.1.ofReal, hKii.2.ofReal⟩
  have hz := ae_eq_zero_of_fourier_eq_zero (fun t => (F t : ℂ) - (K t : ℂ)) (hFc.sub hKc)
    fun l => by
      have hc : Continuous fun t : ℝ => Complex.exp (Complex.I * l * t) := by fun_prop
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub (hFc.continuousOn_mul hc.continuousOn)
        (hKc.continuousOn_mul hc.continuousOn), hcoefF, hcoefK, sub_self]
  have hr_ae : ∀ᵐ t ∂μ, Integrable (fun r => P (t, r)) ν := hPint.prod_right_ae
  rw [ae_restrict_iff' measurableSet_Ioc] at hr_ae
  filter_upwards [hz, hr_ae] with t hzt hrt ht
  refine ⟨hrt (Ioo_subset_Ioc_self ht), ?_⟩
  have := hzt ht
  rw [sub_eq_zero] at this
  exact_mod_cast this


/-- For periodic slices the Poisson formula on one period gives the formula almost
everywhere on the real line. -/
public theorem representation_periodic (F : ℝ → ℝ)
    (hper : Function.Periodic F (2 * π))
    (hFi : IntervalIntegrable F volume (-π) π)
    (hF0 : ∀ᵐ t ∂volume, t ∈ Ioc (-π) π → 0 ≤ F t)
    (hreal : ∀ l : ℤ, (sliceCoeff F l).im = 0)
    (heven : ∀ l : ℤ, sliceCoeff F (-l) = sliceCoeff F l)
    (hHankel : ∀ M : ℕ,
      (Matrix.of fun i j : Fin M => (sliceCoeff F (((i : ℕ) + j : ℕ) : ℤ)).re).PosSemidef)
    {onRight : Prop}
    (hshift : onRight → ∀ M : ℕ,
      (Matrix.of fun i j : Fin M => (sliceCoeff F (((i : ℕ) + j + 1 : ℕ) : ℤ)).re).PosSemidef) :
    IsPoissonSlice F onRight := by
  obtain ⟨ν, hfin, hsupp, hax, hloc⟩ :=
    representation_on_interval F hFi hF0 hreal heven hHankel hshift
  let Good (t : ℝ) :=
    Integrable (fun r => poissonSliceKernel r t) ν ∧ F t = ∫ r, poissonSliceKernel r t ∂ν
  have hperiod : Function.Periodic Good (2 * π) := by
    intro t
    have hk : (fun r => poissonSliceKernel r (t + 2 * π)) = fun r => poissonSliceKernel r t := by
      funext r
      rw [poissonSliceKernel, Real.cos_periodic, ← poissonSliceKernel]
    change (Integrable _ ν ∧ F (t + 2 * π) = ∫ r, poissonSliceKernel r (t + 2 * π) ∂ν) = _
    rw [hper, hk]
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ π :=
    ae_iff.mpr (by simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using measure_singleton π)
  have hloc' : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc (-π) π → Good t := by
    filter_upwards [hloc, hae] with t ht htπ hm
    exact ht ⟨hm.1, lt_of_le_of_ne hm.2 htπ⟩
  have htranslate (n : ℤ) : ∀ᵐ t ∂(volume : Measure ℝ),
      t + n • (2 * π) ∈ Ioc (-π) π → Good (t + n • (2 * π)) :=
    (measurePreserving_add_right volume (n • (2 * π))).quasiMeasurePreserving.ae hloc'
  refine ⟨ν, hfin, hsupp, hax, ?_⟩
  filter_upwards [ae_all_iff.mpr htranslate] with t ht
  let n := toIocDiv Real.two_pi_pos (-π) t
  have hn : t + (-n) • (2 * π) ∈ Ioc (-π) π := by
    rw [neg_zsmul, ← sub_eq_add_neg, self_sub_toIocDiv_zsmul]
    simpa only [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc Real.two_pi_pos (-π) t
  simpa only [hperiod.zsmul (-n) t] using ht (-n) hn

end Phi44.Proofs.Poisson
