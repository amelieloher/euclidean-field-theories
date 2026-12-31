module

public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.P1.Gibbs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FunProp

/-!
# Local Fourier tests for level laws

The finite-coordinate characteristic functions determine local limits.
They factor under independent additive noise, and the tuned spin limit
can be tested against the Fourier exponential of any finite stencil.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44.Proofs

/-- A finite-coordinate Fourier exponential of an infinite field. -/
@[expose] public noncomputable def criticalFlow_fourierTest (s : Finset Site) (a : Site → ℝ)
    (φ : Field) : ℂ := Complex.exp ((↑(∑ i ∈ s, a i * φ i) : ℂ) * Complex.I)

/-- A finite-coordinate Fourier test is continuous in the product topology. -/
public theorem criticalFlow_fourierTest_continuous (s : Finset Site) (a : Site → ℝ) :
    Continuous (criticalFlow_fourierTest s a) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))).mul continuous_const)

/-- Fourier tests turn addition of fields into multiplication. -/
public theorem criticalFlow_fourierTest_add (s : Finset Site) (a : Site → ℝ) (φ ψ : Field) :
    criticalFlow_fourierTest s a (φ + ψ) =
      criticalFlow_fourierTest s a φ * criticalFlow_fourierTest s a ψ := by
  simp only [criticalFlow_fourierTest, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The Fourier expectation of an independent sum factors. -/
public theorem criticalFlow_fourierTest_independent {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → Field} {g : Y → Field} (hf : Measurable f) (hg : Measurable g)
    (s : Finset Site) (a : Site → ℝ) :
    (∫ x, criticalFlow_fourierTest s a x ∂((μ.prod ν).map (fun p => f p.1 + g p.2))) =
      (∫ x, criticalFlow_fourierTest s a (f x) ∂μ) * ∫ y, criticalFlow_fourierTest s a (g y) ∂ν := by
  have hm : Measurable (fun p : X × Y => f p.1 + g p.2) :=
    (hf.comp measurable_fst).add (hg.comp measurable_snd)
  rw [integral_map hm.aemeasurable
    (criticalFlow_fourierTest_continuous s a).aestronglyMeasurable]
  simp_rw [criticalFlow_fourierTest_add]
  exact integral_prod_mul (fun x : X => criticalFlow_fourierTest s a (f x))
    (fun y : Y => criticalFlow_fourierTest s a (g y))

/-- Local convergence with moments gives convergence of the expectation
of the Fourier exponential of any continuous function of finitely
many coordinates. Its sine and cosine are bounded. -/
public theorem criticalFlow_localPhase_limit {μ : ℕ → Measure Field} {ν : Measure Field}
    (hμ : ConvergesLocallyWithMoments μ ν) (s : Finset Site) {F : (s → ℝ) → ℝ}
    (hF : Continuous F) :
    Tendsto (fun n => ∫ φ, Complex.exp ((F (restrictTo s φ) : ℂ) * Complex.I) ∂μ n) atTop
      (𝓝 (∫ φ, Complex.exp ((F (restrictTo s φ) : ℂ) * Complex.I) ∂ν)) := by
  have hc := hμ s (Real.cos ∘ F) (Real.continuous_cos.comp hF) (by
    refine ⟨1, 0, fun x => ?_⟩
    simpa only [Function.comp_apply, pow_zero, mul_one] using Real.abs_cos_le_one (F x))
  have hs := hμ s (Real.sin ∘ F) (Real.continuous_sin.comp hF) (by
    refine ⟨1, 0, fun x => ?_⟩
    simpa only [Function.comp_apply, pow_zero, mul_one] using Real.abs_sin_le_one (F x))
  have he (ρ : Measure Field)
      (h₁ : Integrable (fun φ => Real.cos (F (restrictTo s φ))) ρ)
      (h₂ : Integrable (fun φ => Real.sin (F (restrictTo s φ))) ρ) :
      (∫ φ, Complex.exp ((F (restrictTo s φ) : ℂ) * Complex.I) ∂ρ) =
        (↑(∫ φ, Real.cos (F (restrictTo s φ)) ∂ρ) : ℂ) +
          (↑(∫ φ, Real.sin (F (restrictTo s φ)) ∂ρ) : ℂ) * Complex.I := by
    have hc' : Integrable (fun φ => (Real.cos (F (restrictTo s φ)) : ℂ)) ρ :=
      h₁.ofReal
    have hs' : Integrable (fun φ => (Real.sin (F (restrictTo s φ)) : ℂ)) ρ :=
      h₂.ofReal
    simp_rw [Complex.exp_ofReal_mul_I]
    rw [integral_add hc' (hs'.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  rw [he _ hc.1 hs.1]
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp hc.2.2).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs.2.2).mul_const Complex.I)).congr' ?_
  filter_upwards [hc.2.1, hs.2.1] with n hn hm
  exact (he _ hn hm).symm

end Phi44.Proofs
