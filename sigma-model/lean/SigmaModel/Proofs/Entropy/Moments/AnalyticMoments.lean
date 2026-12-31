module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.Order

/-! # Analytic determination by scalar moments, P2:L5424.
The analytic-order argument is adapted from the formalization of the four-dimensional model,
archive/v1/Phi44/PlusState/MomentDeterminate.lean. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace SigmaModel.EntropyMoments

private theorem interior_exp_of_abs {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (h : Integrable (fun x => Real.exp (c * |f x|)) μ) :
    0 ∈ interior (integrableExpSet f μ) := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hc) fun t ht => ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  refine h.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    t * f x ≤ |t * f x| := le_abs_self _
    _ = |t| * |f x| := abs_mul _ _
    _ ≤ c * |f x| := mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

/-- Exponential integrability near zero and matching power moments give identical
characteristic functions for a real observation. -/
theorem characteristic_eq_of_moments {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {f : X → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hμ : Integrable (fun x => Real.exp (c * |f x|)) μ)
    (hν : Integrable (fun x => Real.exp (c * |f x|)) ν)
    (hm : ∀ n : ℕ, (∫ x, f x ^ n ∂μ) = ∫ x, f x ^ n ∂ν) :
    (∫ x, Complex.exp ((f x : ℂ) * Complex.I) ∂μ) =
      ∫ x, Complex.exp ((f x : ℂ) * Complex.I) ∂ν := by
  let S : Set ℂ := Complex.reLm ⁻¹' {0}
  have ha (ρ : Measure X) (hρ : Integrable (fun x => Real.exp (c * |f x|)) ρ) :
      AnalyticOnNhd ℂ (complexMGF f ρ) S := by
    intro z hz
    apply analyticAt_complexMGF
    have hzero : z.re = 0 := hz
    rw [hzero]
    exact interior_exp_of_abs hf hc hρ
  have hz : (0 : ℂ) ∈ S := by simp [S]
  have h₀μ := ha μ hμ 0 hz
  have h₀ν := ha ν hν 0 hz
  have hd (n : ℕ) : iteratedDeriv n (complexMGF f μ) 0 =
      iteratedDeriv n (complexMGF f ν) 0 := by
    have H (ρ : Measure X) (hρ : Integrable (fun x => Real.exp (c * |f x|)) ρ) :
        iteratedDeriv n (complexMGF f ρ) 0 = ((∫ x, f x ^ n ∂ρ : ℝ) : ℂ) := by
      rw [iteratedDeriv_complexMGF (by simpa using interior_exp_of_abs hf hc hρ) n]
      simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
        integral_complex_ofReal]
    rw [H μ hμ, H ν hν, hm n]
  have ho : analyticOrderAt (fun z => complexMGF f μ z - complexMGF f ν z) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.2
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h₀μ.fun_sub h₀ν)).2
    intro i _
    rw [iteratedDeriv_fun_sub h₀μ.contDiffAt h₀ν.contDiffAt, hd i, sub_self]
  have he : complexMGF f μ =ᶠ[𝓝 0] complexMGF f ν :=
    (analyticOrderAt_eq_top.1 ho).mono fun _ hz' => sub_eq_zero.mp hz'
  have hpre : IsPreconnected S :=
    ((convex_singleton (𝕜 := ℝ) (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hI : Complex.I ∈ S := by simp [S]
  have hEq := (ha μ hμ).eqOn_of_preconnected_of_eventuallyEq (ha ν hν) hpre hz he hI
  simpa only [complexMGF, mul_comm Complex.I] using hEq

end SigmaModel.EntropyMoments
