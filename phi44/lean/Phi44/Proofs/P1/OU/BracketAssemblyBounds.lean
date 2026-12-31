module

public import Phi44.Proofs.P1.OU.RealBracketComparison

/-!
# Assembling the real bracket estimate

Two L² replacements, a mean estimate, and concentration of the
folded corrector give a single L¹ estimate for the actual real bracket.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]

/-- Metric comparison of successive complex gradients in square energy. -/
public theorem ou_gradient_energy_triangle_le (U V W : Ω → κ → ℂ)
    (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ) (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ)
    (hW : ∀ i, MemLp (fun φ => W φ i) 2 μ) :
    (∫ φ, ∑ i, ‖U φ i - W φ i‖ ^ 2 ∂μ) ≤
      2 * (∫ φ, ∑ i, ‖U φ i - V φ i‖ ^ 2 ∂μ) + 2 * (∫ φ, ∑ i, ‖V φ i - W φ i‖ ^ 2 ∂μ) := by
  let a := fun φ => ∑ i, ‖U φ i - V φ i‖ ^ 2
  let b := fun φ => ∑ i, ‖V φ i - W φ i‖ ^ 2
  have ha : Integrable a μ := ou_gradient_energy_integrable _ fun i => (hU i).sub (hV i)
  have hb : Integrable b μ := ou_gradient_energy_integrable _ fun i => (hV i).sub (hW i)
  calc
    _ ≤ ∫ φ, 2 * a φ + 2 * b φ ∂μ := by
      refine integral_mono (ou_gradient_energy_integrable _ fun i => (hU i).sub (hW i))
        ((ha.const_mul _).add (hb.const_mul _)) fun φ => ?_
      simp only [a, b, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hn : ‖U φ i - W φ i‖ ≤ ‖U φ i - V φ i‖ + ‖V φ i - W φ i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
        sq_nonneg (‖U φ i - V φ i‖ - ‖V φ i - W φ i‖)]
    _ = _ := by
      rw [integral_add (ha.const_mul 2) (hb.const_mul 2), integral_const_mul, integral_const_mul]

/-- Quantitative real-bracket concentration with the actual complex
corrector and a bound on its imaginary energy. -/
public theorem ou_real_bracket_assembly [IsProbabilityMeasure μ] (U W : Ω → κ → ℂ)
    (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ) (hW : ∀ i, MemLp (fun φ => W φ i) 2 μ)
    (c : ℝ) :
    let E := fun (V : Ω → κ → ℂ) φ => ∑ i, ‖V φ i‖ ^ 2
    let Wre := fun φ i => ((W φ i).re : ℂ)
    let e := ∫ φ, E (fun ψ i => U ψ i - W ψ i) φ ∂μ
    let d := ∫ φ, E (fun ψ i => W ψ i - Wre ψ i) φ ∂μ
    (∫ φ, |(∑ i, (U φ i).re ^ 2) - c| ∂μ) ≤
      2 * e + 2 * d +
      2 * (Real.sqrt e * (Real.sqrt (∫ φ, E U φ ∂μ) + Real.sqrt (∫ φ, E W φ ∂μ))) +
      (∫ φ, |E W φ - ∫ ψ, E W ψ ∂μ| ∂μ) + |(∫ φ, E U φ ∂μ) - c| := by
  intro E Wre e d
  have hRe (i : κ) : MemLp (fun φ => (W φ i).re) 2 μ := Complex.reCLM.comp_memLp' (hW i)
  have hWre (i : κ) : MemLp (fun φ => Wre φ i) 2 μ := Complex.ofRealCLM.comp_memLp' (hRe i)
  have hGap := (ou_real_bracket_gap_le U (fun φ i => (W φ i).re) hU hRe).trans
    (ou_gradient_energy_triangle_le U W Wre hU hW hWre)
  have hReU : Integrable (fun φ => ∑ i, (U φ i).re ^ 2) μ := by
    refine integrable_finsetSum _ fun i _ => ?_
    have h := Complex.reCLM.comp_memLp' (hU i)
    simp only [pow_two]
    change Integrable ((fun φ => (U φ i).re) * fun φ => (U φ i).re) μ
    exact h.integrable_mul h
  have hErr := (ou_real_bracket_L1_of_comparison (ou_gradient_energy_integrable U hU)
    (ou_gradient_energy_integrable W hW) c)
  have hTriangle : (∫ φ, |(∑ i, (U φ i).re ^ 2) - c| ∂μ) ≤
      (∫ φ, |E U φ - ∑ i, (U φ i).re ^ 2| ∂μ) + ∫ φ, |E U φ - c| ∂μ := by
    have hE := ou_gradient_energy_integrable U hU
    let f := fun φ => |E U φ - ∑ i, (U φ i).re ^ 2|
    let g := fun φ => |E U φ - c|
    have hf : Integrable f μ := (hE.sub hReU).abs
    have hg : Integrable g μ := (hE.sub (integrable_const c)).abs
    rw [← integral_add hf hg]
    refine integral_mono (hReU.sub (integrable_const c)).abs (hf.add hg) fun φ => ?_
    change _ ≤ f φ + g φ
    dsimp only [f, g]
    rw [abs_sub_comm (E U φ)]
    exact abs_sub_le _ _ _
  have hEnergy := ou_gradient_field_bracket_L1_le U W hU hW
  have hh := hTriangle.trans (add_le_add hGap hErr)
  exact hh.trans (by dsimp only [E, e, d]; linarith only [hEnergy])

end Phi44.Proofs
