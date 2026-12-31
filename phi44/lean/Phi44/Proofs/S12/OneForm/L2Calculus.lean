module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of the quadratic and bilinear integrals in the one-form identity. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate InnerProductSpace

namespace Phi44.Proofs.OneForm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integrableNormSq {f : α → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun z => ‖f z‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private theorem normSqIntegral {f : α → ℂ} (hf : MemLp f 2 μ) :
    (∫ z, ‖f z‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

theorem sqNormReal {f : α → ℂ} (hf : MemLp f 2 μ) :
    (∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ).toReal = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (integrableNormSq hf).aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem tendstoLpOfIntegralSq {f : ℕ → α → ℂ} {g : α → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => ∫ z, ‖f n z - g z‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have he (n : ℕ) : dist ((hf n).toLp (f n)) (hg.toLp g) =
      Real.sqrt (∫ z, ‖f n z - g z‖ ^ 2 ∂μ) := by
    change dist _ _ = Real.sqrt (∫ z, ‖(f n - g) z‖ ^ 2 ∂μ)
    rw [dist_eq_norm, ← MemLp.toLp_sub, normSqIntegral ((hf n).sub hg),
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have ht : Tendsto (fun n => Real.sqrt (∫ z, ‖f n z - g z‖ ^ 2 ∂μ)) atTop
      (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h
  rw [Real.sqrt_zero] at ht
  simp_rw [he]
  exact ht

theorem tendstoIntegralNormSq {f : ℕ → α → ℂ} {g : α → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => ∫ z, ‖f n z‖ ^ 2 ∂μ) atTop (𝓝 (∫ z, ‖g z‖ ^ 2 ∂μ)) := by
  simp only [normSqIntegral (hf _), normSqIntegral hg]
  exact h.norm.pow 2

private theorem integralInner {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, conj (f z) * g z ∂μ) = ⟪hf.toLp f, hg.toLp g⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']

theorem integrableInner {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => conj (f z) * g z) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']

theorem tendstoIntegralInner {f g : ℕ → α → ℂ} {a b : α → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (h₁ : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (ha.toLp a)))
    (h₂ : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hb.toLp b))) :
    Tendsto (fun n => ∫ z, conj (f n z) * g n z ∂μ) atTop (𝓝 (∫ z, conj (a z) * b z ∂μ)) := by
  simpa only [integralInner (hf _) (hg _), integralInner ha hb] using h₁.inner h₂

/-- Dominated convergence for squared errors, with a bound on the difference. -/
theorem tendstoLpOfDominated {f : ℕ → α → ℂ} {g : α → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) {bound : α → ℝ}
    (hi : Integrable bound μ)
    (hb : ∀ n, ∀ᵐ z ∂μ, ‖f n z - g z‖ ^ 2 ≤ bound z)
    (he : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendstoLpOfIntegralSq hf hg
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n z => ‖f n z - g z‖ ^ 2) (f := fun _ => (0 : ℝ)) bound
    (fun n => ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow (2 : ℕ))
    hi (fun n => (hb n).mono fun _ hz => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    (he.mono fun z hz => by
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (hz.sub (tendsto_const_nhds (x := g z))).norm.pow 2)
  simpa only [integral_zero] using ht

end Phi44.Proofs.OneForm
