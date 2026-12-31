module

public import Phi44Eps.Proofs.S1112.Free.Heat
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixtures of heat kernels

For a measure `ν` on the heat times `u > 0` with `∫ (1+u)^{-3/2} ν(du) < ∞` the function `mix ν x = ∫ heat u x ν(du)` is, for `x ≠ 0`, the limit as `s ↓ 0` of the inverse Fourier transform of
`e^{-s|q|²} ∫ e^{-u|q|²} ν(du)`. It is continuous away from the origin. For a finite `ν` it has the integral `ν(ℝ)` and the Fourier transform `∫ e^{-u|q|²} ν(du)`.
-/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.FreeField

/-- A measure on heat times for which the mixture of the heat kernels converges away from the origin. -/
structure IsTimes (ν : Measure ℝ) : Prop where
  pos : ∀ᵐ u ∂ν, 0 < u
  int : Integrable (fun u : ℝ => (1 + u) ^ (-(3 / 2 : ℝ))) ν

/-- The mixture of the heat kernels. -/
@[expose] noncomputable def mix (ν : Measure ℝ) (x : Space) : ℝ := ∫ u, heat u x ∂ν

/-- The Laplace transform of `ν` at `|q|²`. -/
@[expose] noncomputable def mixFourier (ν : Measure ℝ) (q : Space) : ℝ := ∫ u, Real.exp (-(u * ‖q‖ ^ 2)) ∂ν

variable {ν : Measure ℝ}

theorem isTimes_of_finite [IsFiniteMeasure ν] (h : ∀ᵐ u ∂ν, 0 < u) : IsTimes ν :=
  ⟨h, Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (h.mono fun _ hu => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))⟩

theorem mix_nonneg (h : ∀ᵐ u ∂ν, 0 < u) (x : Space) : 0 ≤ mix ν x := integral_nonneg_of_ae (h.mono fun _ hu => heat_nonneg hu.le x)

private theorem integrable_joint [SFinite ν] (h : IsTimes ν) {s : ℝ} (hs : 0 < s) :
    Integrable (fun p : ℝ × Space => Real.exp (-((p.1 + s) * ‖p.2‖ ^ 2))) (ν.prod volume) := by
  have hp := Real.pi_pos
  have hm : 0 < min s 1 := lt_min hs one_pos
  refine (integrable_prod_iff (by fun_prop)).2 ⟨h.pos.mono fun u hu => integrable_gauss (b := u + s) (by linarith), ?_⟩
  refine (h.int.const_mul ((Real.pi / min s 1) ^ (3 / 2 : ℝ))).mono' (StronglyMeasurable.integral_prod_right (by fun_prop)).aestronglyMeasurable
    (h.pos.mono fun u hu => ?_)
  have hus : 0 < u + s := by linarith
  have h1 : ∫ q : Space, ‖Real.exp (-((u + s) * ‖q‖ ^ 2))‖ = (Real.pi / (u + s)) ^ (3 / 2 : ℝ) := by
    have := integral_gauss_cos hus 0
    simpa using this
  have h2 : min s 1 * (1 + u) ≤ u + s := by nlinarith [min_le_left s 1, min_le_right s 1]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), h1]
  calc (Real.pi / (u + s)) ^ (3 / 2 : ℝ) ≤ (Real.pi / (min s 1 * (1 + u))) ^ (3 / 2 : ℝ) := by gcongr
    _ = _ := by rw [← div_div, Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]

theorem exp_mul_mixFourier (ν : Measure ℝ) (s : ℝ) (q : Space) :
    Real.exp (-(s * ‖q‖ ^ 2)) * mixFourier ν q = ∫ u, Real.exp (-((u + s) * ‖q‖ ^ 2)) ∂ν := by
  rw [mixFourier, ← integral_const_mul]
  congr 1
  funext u
  rw [← Real.exp_add]
  congr 1
  ring

theorem integrable_mixFourier [SFinite ν] (h : IsTimes ν) {s : ℝ} (hs : 0 < s) : Integrable fun q : Space => Real.exp (-(s * ‖q‖ ^ 2)) * mixFourier ν q := by
  simp_rw [exp_mul_mixFourier]
  exact (integrable_joint h hs).integral_prod_right

theorem integral_mixFourier [SFinite ν] (h : IsTimes ν) {s : ℝ} (hs : 0 < s) (x : Space) :
    (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(s * ‖q‖ ^ 2)) * mixFourier ν q * Real.cos ⟪q, x⟫ = ∫ u, heat (u + s) x ∂ν := by
  have hj : Integrable (fun p : ℝ × Space => Real.exp (-((p.1 + s) * ‖p.2‖ ^ 2)) * Real.cos ⟪p.2, x⟫) (ν.prod volume) :=
    (integrable_joint h hs).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  simp_rw [exp_mul_mixFourier, ← integral_mul_const]
  rw [← integral_integral_swap hj, ← integral_const_mul]
  exact integral_congr_ae (h.pos.mono fun u hu => (heat_eq (by linarith) x).symm)

theorem tendsto_mix (h : IsTimes ν) {x : Space} (hx : x ≠ 0) : Tendsto (fun s => ∫ u, heat (u + s) x ∂ν) (𝓝[>] 0) (𝓝 (mix ν x)) := by
  obtain ⟨C, -, hC⟩ := exists_heat_le (norm_pos_iff.2 hx)
  refine tendsto_integral_filter_of_dominated_convergence (fun u => C * (1 + u) ^ (-(3 / 2 : ℝ))) ?_ ?_ (h.int.const_mul C) ?_
  · exact .of_forall fun s => (measurable_heat.comp (by fun_prop : Measurable fun u : ℝ => (u + s, x))).aestronglyMeasurable
  · refine eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => h.pos.mono fun u hu => ?_
    rw [Real.norm_of_nonneg (heat_nonneg (by linarith) x)]
    exact hC u hu.le _ (by linarith) x le_rfl
  · refine h.pos.mono fun u hu => ?_
    have h1 : Tendsto (fun s : ℝ => u + s) (𝓝 0) (𝓝 u) := by simpa using (continuous_const_add u).tendsto 0
    exact ((continuousAt_heat hu x).tendsto.comp h1).mono_left nhdsWithin_le_nhds

theorem continuousOn_mix (h : IsTimes ν) : ContinuousOn (mix ν) {0}ᶜ := by
  intro x hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨C, -, hC⟩ := exists_heat_le (half_pos hx')
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun u => C * (1 + u) ^ (-(3 / 2 : ℝ))) ?_ ?_ (h.int.const_mul C) (.of_forall fun u => (continuous_heat u).continuousAt)
  · exact .of_forall fun y => (measurable_heat.comp (by fun_prop : Measurable fun u : ℝ => (u, y))).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hx'))] with y hy
    refine h.pos.mono fun u hu => ?_
    rw [Real.norm_of_nonneg (heat_nonneg hu.le y)]
    exact hC u hu.le u le_rfl y hy.le

section Finite

variable [IsFiniteMeasure ν] (h : ∀ᵐ u ∂ν, 0 < u)
include h

private theorem integrable_heat_joint : Integrable (fun p : ℝ × Space => heat p.1 p.2) (ν.prod volume) := by
  refine (integrable_prod_iff measurable_heat.aestronglyMeasurable).2 ⟨h.mono fun u hu => integrable_heat hu, ?_⟩
  refine (integrable_const (1 : ℝ)).congr (h.mono fun u hu => ?_)
  simp_rw [fun x => Real.norm_of_nonneg (heat_nonneg hu.le x)]
  exact (integral_heat_one hu).symm

theorem integrable_mix : Integrable (mix ν) := (integrable_heat_joint h).integral_prod_right

theorem integral_mix_cos (q : Space) : ∫ x, mix ν x * Real.cos ⟪q, x⟫ = mixFourier ν q := by
  have hj : Integrable (fun p : ℝ × Space => heat p.1 p.2 * Real.cos ⟪q, p.2⟫) (ν.prod volume) :=
    (integrable_heat_joint h).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  simp_rw [mix, ← integral_mul_const]
  rw [← integral_integral_swap hj]
  exact integral_congr_ae (h.mono fun u hu => integral_heat_cos hu q)

/-- The bound away from the origin by the total mass. -/
theorem mix_le {x : Space} (hx : x ≠ 0) : mix ν x ≤ 2 * (Real.pi * ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ν.real univ := by
  have hb : ∀ᵐ u ∂ν, heat u x ≤ 2 * (Real.pi * ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) := h.mono fun u hu => heat_le_const hu.le (norm_pos_iff.2 hx) le_rfl
  refine (integral_mono_of_nonneg (h.mono fun u hu => heat_nonneg hu.le x) (integrable_const _) hb).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]

end Finite

end Phi44Eps.Proofs.FreeField
