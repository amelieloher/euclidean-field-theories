module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.SHF.LimitProps.MeanKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Masses started from a disk: basic identities (SHF paper, Lemma 6.2)

Source: `paper-shf/sections/06-fluctuations.tex:76-83` (`D_T(q) = log ∬ 𝒰_q(x) 𝒵_{0,T}(x,y) dx dy`)
and `06:103-106`, `06:116`.

* `mass_withDensity`: the mass of the law `g(x,y) p_{t-s}(y-x) dx dy` is `∬ g Π^I_{s,t}`.
* `lintegral_uniformDisk_kernelFlow`: `∬ 𝒰_q(x) 𝒵_{0,T}(dx,dy) = ∬ 𝒰_q(x) Π_{0,T}(x,y)`.
* `diskLaw q t`: the law `𝒰_q(x) p_t(y-x) dx dy`, a probability measure (`diskLaw_isProb`).
* `uniformDisk_le_heatKernel`: `𝒰_{d√T} ≤ C(d) p_T` with `C(d) = 2e^{d²/2}/d²`;
  `uniformDisk_ge`: `𝒰_{d√T} ≥ (d²T)⁻¹ 𝒰_1` for `d√T ≥ 1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

section Kernels

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The kernel `Π^I_{s,t}` is jointly measurable in the ends at each sample point. -/
theorem measurable_transitionKernel (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {I : Set ℝ} (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) (ω : Ω) :
    Measurable fun z : Plane × Plane => transitionKernel η d v ξ I s t z.1 z.2 ω := by
  have h := ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 I hI).2.1
  exact h.comp (f := fun z : Plane × Plane => (z, ω)) (measurable_id.prodMk measurable_const)

/-- The kernel `Π^I_{s,t}` is jointly measurable in the ends and the sample point. -/
theorem measurable_transitionKernel_uncurry (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {I : Set ℝ} (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) :
    Measurable fun p : (Plane × Plane) × Ω => transitionKernel η d v ξ I s t p.1.1 p.1.2 p.2 :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 I hI).2.1

omit [IsProbabilityMeasure P] in
/-- **The mass of a law with a density against `p_{t-s}`**: for `ν(dx,dy) = g(x,y) p_{t-s}(y-x)`,
`M^I_ν = ∬ g Π^I_{s,t}`, at every sample point. -/
theorem mass_withDensity (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {I : Set ℝ}
    (hI : MeasurableSet I) (s t : ℝ) {g : Plane × Plane → ℝ≥0∞} (hg : Measurable g) (ω : Ω) :
    mass η d v ξ I s t (ProbabilityTheory.Kernel.const Ω ((volume : Measure (Plane × Plane)).withDensity
        fun z => g z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)))) ω =
      ∫⁻ z, g z * transitionKernel η d v ξ I s t z.1 z.2 ω := by
  have hl : (0 : ℝ≥0∞) < ⊤ := ENNReal.zero_lt_top
  have hin := Foundations.Measurability.measurable_inner η hd hv hl hξ.measurable_uncurry hI s t
    (G := 1) measurable_const
  have hin' : Measurable fun z : Plane × Plane =>
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) ∂bridge s t z.1 z.2 := by
    have := hin.comp (measurable_id.prodMk (measurable_const (a := ω)))
    simpa only [Pi.one_apply, one_mul, Function.comp_def, id] using this
  have hh : Measurable fun z : Plane × Plane => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) :=
    (measurable_ofReal_heatKernel _).comp (measurable_snd.sub measurable_fst)
  unfold mass
  have hgh : Measurable fun z : Plane × Plane =>
      g z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := hg.mul hh
  rw [ProbabilityTheory.Kernel.const_apply, lintegral_withDensity_eq_lintegral_mul _ hgh hin']
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, transitionKernel]
  ring

/-- `∫ F d𝒵_{0,T} = ∫ Π_{0,T} F` (a restatement of `LimitProps.lintegral_kernelFlow_eq`). -/
theorem lintegral_kernelFlow (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ}
    (hst : s < t) {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) (ω : Ω) :
    ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω) =
      ∫⁻ z, F z * transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω := by
  rw [LimitProps.lintegral_kernelFlow_eq η hξ hd hv hst hF]
  exact lintegral_congr fun z => mul_comm _ _

end Kernels

/-- The uniform density is measurable. -/
theorem measurable_uniformDisk (q : ℝ) : Measurable (uniformDisk q) :=
  measurable_const.mul (measurable_const.indicator measurableSet_closedBall)

theorem uniformDisk_nonneg (q : ℝ) (x : Plane) : 0 ≤ uniformDisk q x := by
  unfold uniformDisk
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- `∫ 𝒰_q = 1`. -/
theorem lintegral_uniformDisk {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, ENNReal.ofReal (uniformDisk q x) = 1 := by
  have he : (fun x => ENNReal.ofReal (uniformDisk q x)) =
      (Metric.closedBall (0 : Plane) q).indicator fun _ => ENNReal.ofReal (Real.pi * q ^ 2)⁻¹ := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : Plane) q <;> simp [uniformDisk, hx]
  rw [he, lintegral_indicator_const measurableSet_closedBall,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hq.le]
  have h1 : ENNReal.ofReal Real.pi ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 Real.pi_pos
  have h2 : ENNReal.ofReal q ^ 2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.2 hq)
  rw [mul_comm (ENNReal.ofReal q ^ 2), ENNReal.inv_mul_cancel (mul_ne_zero h1 h2)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]

/-- The law `𝒰_q(x) p_t(y-x) dx dy`. -/
@[expose] noncomputable def diskLaw (q t : ℝ) : Measure (Plane × Plane) :=
  (volume : Measure (Plane × Plane)).withDensity fun z =>
    ENNReal.ofReal (uniformDisk q z.1) * ENNReal.ofReal (heatKernel t (z.2 - z.1))

theorem diskLaw_isProb {q t : ℝ} (hq : 0 < q) (ht : 0 < t) : IsProbabilityMeasure (diskLaw q t) := by
  constructor
  have hm : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (uniformDisk q z.1) * ENNReal.ofReal (heatKernel t (z.2 - z.1)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_uniformDisk q).comp measurable_fst)).mul
      ((measurable_ofReal_heatKernel _).comp (measurable_snd.sub measurable_fst))
  rw [diskLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ x : Plane, ∫⁻ y : Plane, ENNReal.ofReal (uniformDisk q x) *
      ENNReal.ofReal (heatKernel t (y - x)) = ENNReal.ofReal (uniformDisk q x) := by
    intro x
    have hmx : Measurable fun y : Plane => ENNReal.ofReal (heatKernel t (y - x)) :=
      (measurable_ofReal_heatKernel t).comp (measurable_id.sub_const x)
    rw [lintegral_const_mul _ hmx, lintegral_heatKernel_sub_right ht, mul_one]
  simp_rw [hin]
  exact lintegral_uniformDisk hq

/-- **`𝒰_{d√T} ≤ C(d) p_T`** with `C(d) = 2 e^{d²/2}/d²`. -/
theorem uniformDisk_le_heatKernel {d T : ℝ} (hd : 0 < d) (hT : 0 < T) (x : Plane) :
    uniformDisk (d * Real.sqrt T) x ≤ 2 * Real.exp (d ^ 2 / 2) / d ^ 2 * heatKernel T x := by
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) (d * Real.sqrt T)
  · have hxn : ‖x‖ ^ 2 ≤ d ^ 2 * T := by
      have h := mem_closedBall_zero_iff.1 hx
      have h0 := norm_nonneg x
      calc ‖x‖ ^ 2 ≤ (d * Real.sqrt T) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = d ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT.le]
    have hq : (d * Real.sqrt T) ^ 2 = d ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT.le]
    simp only [uniformDisk, indicator_of_mem hx, mul_one, hq, heatKernel]
    have he : Real.exp (-(d ^ 2) / 2) ≤ Real.exp (-‖x‖ ^ 2 / (2 * T)) := by
      refine Real.exp_le_exp.2 ?_
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hpos : 0 < Real.exp (d ^ 2 / 2) := Real.exp_pos _
    have hkey : Real.exp (d ^ 2 / 2) * Real.exp (-(d ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, show d ^ 2 / 2 + -d ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [show 2 * Real.exp (d ^ 2 / 2) / d ^ 2 * ((2 * Real.pi * T)⁻¹ *
        Real.exp (-‖x‖ ^ 2 / (2 * T))) = (Real.pi * (d ^ 2 * T))⁻¹ *
        (Real.exp (d ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / (2 * T))) by
      field_simp]
    have hc : 0 < (Real.pi * (d ^ 2 * T))⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left he hpos.le]
  · simp only [uniformDisk, indicator_of_notMem hx, mul_zero]
    have : 0 ≤ heatKernel T x := (Foundations.HeightHeat.kernel_pos hT x).le
    positivity

/-- **`𝒰_{d√T} ≥ (d²T)⁻¹ 𝒰_1`** when `d√T ≥ 1`. -/
theorem uniformDisk_ge {d T : ℝ} (hd : 0 < d) (hT : 0 < T) (h1 : 1 ≤ d * Real.sqrt T)
    (x : Plane) : (d ^ 2 * T)⁻¹ * uniformDisk 1 x ≤ uniformDisk (d * Real.sqrt T) x := by
  have hq : (d * Real.sqrt T) ^ 2 = d ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT.le]
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) 1
  · have hx' : x ∈ Metric.closedBall (0 : Plane) (d * Real.sqrt T) :=
      Metric.closedBall_subset_closedBall h1 hx
    simp only [uniformDisk, indicator_of_mem hx, indicator_of_mem hx', mul_one, hq, one_pow]
    exact le_of_eq (by field_simp)
  · simp only [uniformDisk, indicator_of_notMem hx, mul_zero]
    exact uniformDisk_nonneg _ x

end KPZ.SHF.DiskMassProof

end
