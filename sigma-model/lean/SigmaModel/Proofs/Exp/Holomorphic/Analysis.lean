module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Holomorphic bounded integrals and series, for the disk argument at L7030–L7037. -/

public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace SigmaModel.HolomorphicAnalysis

/-- Cauchy's derivative bound on a common smaller disk. -/
theorem derivative_bound {U : Set ℂ} {f : ℂ → ℂ} {x : ℂ} {R B : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hR : 0 < R)
    (hd : closedBall x R ⊆ U) (hb : ∀ z ∈ U, ‖f z‖ ≤ B) :
    ‖deriv f x‖ ≤ B / R := by
  rw [← Complex.cderiv_eq_deriv hU hf hR hd]
  exact Complex.norm_cderiv_le hR fun z hz => hb z (hd (sphere_subset_closedBall hz))

/-- A uniformly bounded pointwise limit of holomorphic functions is holomorphic. -/
theorem locallyUniformlyOn_of_bounded {ι : Type*} {p : Filter ι} [p.NeBot]
    {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {B : ℝ}
    (hU : IsOpen U) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hb : ∀ i z, z ∈ U → ‖F i z‖ ≤ B)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) p (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f p U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : ball x (R / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hball
  have hderiv (i : ι) (z : ℂ) (hz : z ∈ ball x (R / 2)) :
      ‖deriv (F i) z‖ ≤ B / (R / 2) := by
    apply derivative_bound hU (hF i) (by positivity) _ (hb i)
    intro w hw
    apply hball
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w z x]
  have hL (i : ι) (z : ℂ) (hz : z ∈ ball x (R / 2)) :
      dist (F i z) (F i x) ≤ B / (R / 2) * dist z x := by
    simp only [dist_eq_norm]
    exact (convex_ball x (R / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hF i).differentiableAt (hU.mem_nhds (hsub hw))) (hderiv i)
      (mem_ball_self (by positivity)) hz
  have hlim (z : ℂ) (hz : z ∈ ball x (R / 2)) :
      dist (f z) (f x) ≤ B / (R / 2) * dist z x :=
    le_of_tendsto_of_tendsto' ((ht z (hsub hz)).dist (ht x hx)) tendsto_const_nhds
      fun i => hL i z hz
  have hB : 0 ≤ B / (R / 2) := by
    have ⟨i⟩ : Nonempty ι := Filter.nonempty_of_neBot p
    exact div_nonneg ((norm_nonneg _).trans (hb i x hx)) (by positivity)
  let ρ := min (R / 2) (ε / (3 * (B / (R / 2) + 1)))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht x hx) (ε / 3) (by positivity)] with i hi z hz
  have hz' := ball_subset_ball (min_le_left _ _) hz
  have hzρ : dist z x < ε / (3 * (B / (R / 2) + 1)) :=
    ball_subset_ball (min_le_right _ _) hz
  have hsmall : B / (R / 2) * dist z x < ε / 3 := by
    have hh := (lt_div_iff₀ (show 0 < 3 * (B / (R / 2) + 1) by positivity)).mp hzρ
    nlinarith [dist_nonneg (x := z) (y := x)]
  have h1 := hlim z hz'
  have h2 := hL i z hz'
  have h3 := dist_triangle (f z) (f x) (F i z)
  have h4 := dist_triangle (f x) (F i x) (F i z)
  rw [dist_comm (f x) (F i x), dist_comm (F i x) (F i z)] at h4
  linarith

/-- Differentiation of a bounded holomorphic integrand on a finite measure space. -/
theorem differentiableOn_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {U : Set ℂ} {F : ℂ → Ω → ℂ} {B : ℝ}
    (hU : IsOpen U) (hf : ∀ a, DifferentiableOn ℂ (fun z => F z a) U)
    (hm : ∀ z ∈ U, Measurable (F z)) (hb : ∀ z ∈ U, ∀ a, ‖F z a‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ∫ a, F z a ∂μ) U := by
  classical
  intro x hx
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : ball x (R / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hball
  let F' (z : ℂ) (a : Ω) := deriv (fun w => F w a) z
  have hd (z : ℂ) (hz : z ∈ U) (a : Ω) :
      HasDerivAt (fun w => F w a) (F' z a) z :=
    ((hf a).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hmeas : Measurable (F' x) := by
    let D (w : ℂ) (a : Ω) := if w ∈ U then slope (fun z => F z a) x w else 0
    apply measurable_of_tendsto_metrizable' (𝓝[≠] x) (f := D)
    · intro w
      by_cases hw : w ∈ U
      · simp only [D, ite_eq_left hw, slope, vsub_eq_sub, smul_eq_mul]
        exact measurable_const.mul ((hm w hw).sub (hm x hx))
      · simp [D, hw]
    · rw [tendsto_pi_nhds]
      intro a
      apply (hd x hx a).tendsto_slope.congr'
      have hmem : ∀ᶠ w in 𝓝 x, w ∈ U := hU.mem_nhds hx
      filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with w hw
      simp [D, hw]
  have hB (z : ℂ) (hz : z ∈ ball x (R / 2)) (a : Ω) : ‖F' z a‖ ≤ B / (R / 2) := by
    apply derivative_bound hU (hf a) (by positivity) _ (fun w hw => hb w hw a)
    intro w hw
    apply hball
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w z x]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (s := ball x (R / 2))
    (bound := fun _ => B / (R / 2)) (ball_mem_nhds x (by positivity))
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => (hm z hz).aestronglyMeasurable)
    ((integrable_const B).mono' (hm x hx).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb x hx)))
    hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a z hz => hB z hz a)
    (integrable_const _)
    (Filter.Eventually.of_forall fun a z hz => hd z (hsub hz) a)
  exact h.2.differentiableAt.differentiableWithinAt

/-- A pointwise uniform bound on the absolute finite subsums gives a holomorphic series. -/
theorem differentiableOn_tsum_of_bounded_sums {ι : Type*}
    {U : Set ℂ} {F : ι → ℂ → ℂ} {B : ℝ}
    (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (F i) U)
    (hb : ∀ z ∈ U, ∀ Y : Finset ι, ∑ i ∈ Y, ‖F i z‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ∑' i, F i z) U := by
  have hs (z : ℂ) (hz : z ∈ U) : Summable fun i => F i z := by
    exact (summable_of_sum_le (fun i => norm_nonneg (F i z)) (hb z hz)).of_norm
  have hd (Y : Finset ι) : DifferentiableOn ℂ (fun z => ∑ i ∈ Y, F i z) U :=
    DifferentiableOn.fun_sum fun i _ => hf i
  have hc := locallyUniformlyOn_of_bounded hU hd
    (fun Y z hz => (norm_sum_le _ _).trans (hb z hz Y))
    (fun z hz => (hs z hz).hasSum)
  exact hc.differentiableOn (Filter.Eventually.of_forall hd) hU

end SigmaModel.HolomorphicAnalysis
