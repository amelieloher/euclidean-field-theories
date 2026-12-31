module

public import Phi44.Proofs.P1.OU.GradientBracketError
import Mathlib.Analysis.Complex.Basic

/-!
# Real bracket comparison

The complex Fourier superposition has a real tested observable. Its
real bracket can be compared with the complex bracket by approximating
the complex gradient with a real-valued corrector gradient.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]

/-- Bracket energies are integrable when their component gradients
are square integrable. -/
public theorem ou_gradient_energy_integrable (U : Ω → κ → ℂ)
    (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ) :
    Integrable (fun φ => ∑ i, ‖U φ i‖ ^ 2) μ := by
  refine integrable_finsetSum _ fun i _ => ?_
  simp only [pow_two]
  change Integrable ((fun φ => ‖U φ i‖) * fun φ => ‖U φ i‖) μ
  exact (hU i).norm.integrable_mul (hU i).norm

/-- The gap between the complex energy and the real bracket is controlled
by the squared gradient error to a real candidate. -/
public theorem ou_real_bracket_gap_le (U : Ω → κ → ℂ) (V : Ω → κ → ℝ)
    (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ) (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ) :
    (∫ φ, |(∑ i, ‖U φ i‖ ^ 2) - ∑ i, (U φ i).re ^ 2| ∂μ) ≤
      ∫ φ, ∑ i, ‖U φ i - (V φ i : ℂ)‖ ^ 2 ∂μ := by
  have hI : Integrable (fun φ => ∑ i, (U φ i).re ^ 2) μ := by
    refine integrable_finsetSum _ fun i _ => ?_
    have h := Complex.reCLM.comp_memLp' (hU i)
    simp only [pow_two]
    change Integrable ((fun φ => (U φ i).re) * fun φ => (U φ i).re) μ
    exact h.integrable_mul h
  have hUV (i : κ) : MemLp (fun φ => U φ i - (V φ i : ℂ)) 2 μ :=
    (hU i).sub (Complex.ofRealCLM.comp_memLp' (hV i))
  refine integral_mono ((ou_gradient_energy_integrable U hU).sub hI).abs
    (ou_gradient_energy_integrable _ hUV) fun φ => ?_
  rw [← Finset.sum_sub_distrib]
  have hid (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hid, add_sub_cancel_left]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- A bracket's deviation from a deterministic target is controlled
by the deviation of a comparison bracket from its own mean, the
replacement cost counted twice, and the original mean error. -/
public theorem ou_real_bracket_L1_of_comparison [IsProbabilityMeasure μ] {U V : Ω → ℝ}
    (hU : Integrable U μ) (hV : Integrable V μ) (c : ℝ) :
    (∫ φ, |U φ - c| ∂μ) ≤
      2 * (∫ φ, |U φ - V φ| ∂μ) + (∫ φ, |V φ - ∫ ψ, V ψ ∂μ| ∂μ) +
        |(∫ φ, U φ ∂μ) - c| := by
  let v := ∫ ψ, V ψ ∂μ
  let u := ∫ ψ, U ψ ∂μ
  have hUV : Integrable (fun φ => |U φ - V φ|) μ := (hU.sub hV).abs
  have hVv : Integrable (fun φ => |V φ - v|) μ := (hV.sub (integrable_const v)).abs
  have hmean : |v - u| ≤ ∫ φ, |U φ - V φ| ∂μ := by
    rw [abs_sub_comm, show u - v = ∫ φ, U φ - V φ ∂μ from (integral_sub hU hV).symm]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun φ => U φ - V φ)
  have he (φ : Ω) : |U φ - c| ≤ |U φ - V φ| + |V φ - v| + |v - u| + |u - c| := by
    calc
      _ ≤ |U φ - V φ| + |V φ - c| := abs_sub_le _ _ _
      _ ≤ |U φ - V φ| + (|V φ - v| + (|v - u| + |u - c|)) := by
        gcongr
        exact (abs_sub_le (V φ) v c).trans (add_le_add (le_refl _) (abs_sub_le v u c))
      _ = _ := by ring
  refine (integral_mono ((hU.sub (integrable_const c)).abs)
    (((hUV.add hVv).add (integrable_const _)).add (integrable_const _)) he).trans ?_
  have hsplit : (∫ φ, |U φ - V φ| + |V φ - v| + |v - u| + |u - c| ∂μ) =
      (∫ φ, |U φ - V φ| ∂μ) + (∫ φ, |V φ - v| ∂μ) + |v - u| + |u - c| := by
    have e₁ := integral_add ((hUV.add hVv).add (integrable_const |v - u|)) (integrable_const |u - c|)
    have e₂ := integral_add (hUV.add hVv) (integrable_const |v - u|)
    have e₃ := integral_add hUV hVv
    have hm : μ.real Set.univ = 1 := by simp [measureReal_def]
    simp only [Pi.add_apply, integral_const, hm, smul_eq_mul, one_mul] at e₁ e₂ e₃
    rw [e₁, e₂, e₃]
  change (∫ φ, |U φ - V φ| + |V φ - v| + |v - u| + |u - c| ∂μ) ≤
    2 * (∫ φ, |U φ - V φ| ∂μ) + (∫ φ, |V φ - v| ∂μ) + |u - c|
  rw [hsplit]
  linarith

end Phi44.Proofs
