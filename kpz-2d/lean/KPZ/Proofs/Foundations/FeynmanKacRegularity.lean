module

public import KPZ.Statements.Sec05.Background
import KPZ.Proofs.Foundations.FeynmanKacRegularity.Spatial
import KPZ.Proofs.Foundations.FeynmanKacRegularity.Time
import KPZ.Proofs.Foundations.FeynmanKacRegularity.ShortTime
import KPZ.Proofs.Foundations.FeynmanKacRegularity.GaussianStep
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Classical regularity of the Feynman–Kac kernel ratio

Source: the terminal equation in Step 1 of the proof of Proposition 5.6
and the bridge splitting rule in Section 8.2.
Split off a short terminal bridge. Its potential contributes `V y` times
the ratio, and the free joining step contributes the Laplacian and drift.
-/

open Filter MeasureTheory Set Laplacian
open scoped ENNReal Topology

namespace KPZ.Foundations

open FeynmanKacRegularity

private theorem terminal_potential_step {n : ℕ} {V : Config n → ℝ} (hV : Continuous V)
    {M K : ℝ} (hM : ∀ z, ‖V z‖ ≤ M) {t : ℝ} (ht : 0 < t) (x y : Config n)
    (hK : ∀ z, ‖ratio V t x z‖ ≤ K) :
    Tendsto (fun h => ∫ g, ratio V t x (joining t h x y g) *
      ((ratio V h (joining t h x y g) y - 1) / h) ∂gaussianLaw n) (𝓝[>] 0)
      (𝓝 (V y * ratio V t x y)) := by
  let F (h : ℝ) (g : Config n) :=
    ratio V t x (joining t h x y g) * ((ratio V h (joining t h x y g) y - 1) / h)
  have hc := continuous_ratio hV hM
  have hJ (h : ℝ) : Continuous (joining t h x y) := by unfold joining; fun_prop
  have hl (g : Config n) : Tendsto (fun h => F h g) (𝓝[>] 0) (𝓝 (ratio V t x y * V y)) := by
    have H : Continuous (ratio V t x) :=
      hc.comp (show Continuous (fun z => ((t, x, z) : FeynmanKac.Params n)) by fun_prop)
    exact (H.continuousAt.tendsto.comp (tendsto_joining ht x y g)).mul
      (ratio_short_time hV hM (tendsto_joining ht x y g))
  have hm (h : ℝ) : Continuous (F h) := by
    have h₁ : Continuous (fun z => ratio V t x z) :=
      hc.comp (show Continuous (fun z => ((t, x, z) : FeynmanKac.Params n)) by fun_prop)
    have h₂ : Continuous (fun z => ratio V h z y) :=
      hc.comp (show Continuous (fun z => ((h, z, y) : FeynmanKac.Params n)) by fun_prop)
    exact (h₁.comp (hJ h)).mul ((((h₂.comp (hJ h)).sub continuous_const).div_const h))
  have hb : ∃ C, ∀ᶠ h in 𝓝[>] 0, ∀ᵐ g ∂gaussianLaw n, ‖F h g‖ ≤ C := by
    refine ⟨K * (2 * M), ?_⟩
    have hs : ∀ᶠ h in 𝓝 (0 : ℝ), h * M < 1 :=
      (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simp)
    filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds] with h hh h'
    refine ae_of_all _ fun g => ?_
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul (hK _) (ratio_short_time_bound hV hM _ _ hh h'.le)
      (norm_nonneg _) ((norm_nonneg _).trans (hK y))
  have H := tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun h => (hm h).aestronglyMeasurable) hb (ae_of_all _ hl)
  simpa only [F, integral_const, probReal_univ, one_smul, mul_comm (ratio V t x y) (V y)] using H

private theorem ratio_classical_equation {n : ℕ} {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ C)
    {t : ℝ} (ht : 0 < t) (x y : Config n) :
    HasDerivAt (fun r => ratio V r x y)
      ((∑ i, Δ (fun z : Plane => ratio V t x (Function.update y i z)) (y i)) / 2 -
        t⁻¹ * fderiv ℝ (ratio V t x) y (y - x) + V y * ratio V t x y) t := by
  obtain ⟨M, hM⟩ := hB 0
  simp only [norm_iteratedFDeriv_zero] at hM
  obtain ⟨D, hD⟩ := hB 1
  simp only [norm_iteratedFDeriv_one] at hD
  have hdt := differentiableAt_ratio_time (hV.of_le (by simp)) hM hD x y ht
  have hder := hdt.hasDerivAt
  have hright := hder.tendsto_slope_zero_right
  let f := ratio V t x
  have hf : ContDiff ℝ 2 f := (ratio_spatial_series hV hB t x).contDiff.of_le (by simp)
  have hb (j : ℕ) : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ C := by
    obtain ⟨C, hC⟩ := ratio_spatial_bound hV hB j |t|
    exact ⟨C, hC t le_rfl x⟩
  obtain ⟨K, hK⟩ := hb 0
  simp only [norm_iteratedFDeriv_zero] at hK
  obtain ⟨K₁, hK₁⟩ := hb 1
  simp only [norm_iteratedFDeriv_one] at hK₁
  obtain ⟨K₂, hK₂⟩ := hb 2
  have hl := (joining_free_step hf hK hK₁ hK₂ ht x y).add
    (terminal_potential_step hV.continuous hM ht x y hK)
  have hrw :
      (fun h => h⁻¹ • (ratio V (t + h) x y - ratio V t x y)) =ᶠ[𝓝[>] 0]
        fun h => (((∫ g, f (joining t h x y g) ∂gaussianLaw n) - f y) / h) +
          ∫ g, f (joining t h x y g) * ((ratio V h (joining t h x y g) y - 1) / h)
            ∂gaussianLaw n := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
    let A (g : Config n) := f (joining t h x y g)
    let B (g : Config n) := ratio V h (joining t h x y g) y
    have hJ : Continuous (joining t h x y) := by unfold joining; fun_prop
    have hA : Continuous A := hf.continuous.comp hJ
    have hC := continuous_ratio hV.continuous hM
    have hB' : Continuous B := (hC.comp (show Continuous
      (fun z => ((h, z, y) : FeynmanKac.Params n)) by fun_prop)).comp hJ
    obtain ⟨L, hL⟩ := ratio_spatial_bound hV hB 0 |h|
    simp only [norm_iteratedFDeriv_zero] at hL
    have hiA : Integrable A (gaussianLaw n) :=
      Integrable.of_bound hA.aestronglyMeasurable K (ae_of_all _ fun g => hK _)
    have hiAB : Integrable (fun g => A g * B g) (gaussianLaw n) :=
      Integrable.of_bound (hA.mul hB').aestronglyMeasurable (K * L) (ae_of_all _ fun g => by
        rw [norm_mul]
        exact mul_le_mul (hK _) (hL h le_rfl _ _) (norm_nonneg _) ((norm_nonneg _).trans (hK y)))
    have he (g : Config n) : A g * ((B g - 1) / h) = (A g * B g - A g) / h := by ring
    rw [ratio_split hV.continuous hM ht hh, smul_eq_mul]
    change h⁻¹ * ((∫ g, A g * B g ∂gaussianLaw n) - f y) =
      ((∫ g, A g ∂gaussianLaw n) - f y) / h + ∫ g, A g * ((B g - 1) / h) ∂gaussianLaw n
    simp_rw [he, integral_div, integral_sub hiAB hiA]
    ring
  have he := tendsto_nhds_unique (hright.congr' hrw) hl
  rw [he] at hder
  have hyx : fderiv ℝ f y (x - y) = -fderiv ℝ f y (y - x) := by
    rw [← neg_sub, map_neg]
  change HasDerivAt (fun r => ratio V r x y)
    ((∑ i, Δ (fun z : Plane => f (Function.update y i z)) (y i)) / 2 +
      t⁻¹ * fderiv ℝ f y (x - y) + V y * f y) t at hder
  rw [hyx, mul_neg, ← sub_eq_add_neg] at hder
  exact hder

/-- The Brownian bridge ratio is a smooth classical solution in the terminal variable. -/
public theorem feynmanKacRegularity : FeynmanKacRegularity.Stmt := by
  intro n V hV hB
  obtain ⟨M, hM⟩ := hB 0
  simp only [norm_iteratedFDeriv_zero] at hM
  refine ⟨ratio V, fun t ht x y => ratio_factorization hV.continuous hM ht x y,
    ratio_zero V, (continuous_ratio hV.continuous hM).continuousOn,
    fun t _ x => (ratio_spatial_series hV hB t x).contDiff, ?_, ?_⟩
  · intro j T
    obtain ⟨C, hC⟩ := ratio_spatial_bound hV hB j T
    exact ⟨C, fun t ht => hC t (by rw [abs_of_pos ht.1]; exact ht.2)⟩
  · exact fun t ht x y => ratio_classical_equation hV hB ht x y

end KPZ.Foundations
