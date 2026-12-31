module

public import KPZ.Statements.Weak.Measurements
public import KPZ.Statements.Sec06.Step
import KPZ.Proofs.Observation.Law
import KPZ.Proofs.Observation.Expansion
import KPZ.Proofs.Observation.WeakRadius
import KPZ.Proofs.Sec06.Step

/-!
# Paper 1, Propositions 6.14, 6.16 and 6.17

Propositions 6.14 and 6.16 are the instances ν = δ₁ of the general-law Propositions 6.11 and 6.13
of the original paper (`KPZ.Observation.scalarMeasurementsExpansion`, `KPZ.Observation.weakRadiusMeasurements`);
the coupling of paper 1 is 2π times the one in the normalisation of the original paper. Proposition 6.17 is the original paper's
Proposition 6.14 (`KPZ.sumInverseCouplingStepErrors`) at a = 2, with the coupling divided by 2π.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak

open Observation

private theorem integrable_dirac_section {μ : Measure Height} [IsProbabilityMeasure μ]
    {F : ℝ → Height → ℝ}
    (h : Integrable (fun z : ℝ × Height => F z.1 z.2) ((Measure.dirac (1 : ℝ)).prod μ)) :
    Integrable (F 1) μ := by
  rw [Measure.dirac_prod] at h
  exact h.comp_measurable measurable_prodMk_left

/-- Proposition 6.14 of paper 1. -/
public theorem measurementsExpansion : MeasurementsExpansion.Stmt := by
  intro η k
  obtain ⟨u₀, θ, C, hu₀, hθ, hC, A, B, hAB, hmain⟩ :=
    Observation.scalarMeasurementsExpansion _ (isObservationLaw_dirac one_pos) η k
  refine ⟨u₀, θ, C, hu₀, hθ, hC, A, B, hAB, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u Φ Ψ
  obtain ⟨hMom, hP, hQ, hE⟩ := hmain Ω P l ξ hξ hl hlt d v hw μ hμ
  let := hμ.1
  refine ⟨hMom 1 ⟨zero_le_one, le_rfl⟩,
    integrable_dirac_section (F := fun t => condVariance η d v P ξ t Φ) hP,
    integrable_dirac_section (F := fun t => condVariance η d v P ξ t Ψ) hQ, fun i => ?_⟩
  rw [pointVariance_eq_dirac, measuredNoise_eq_dirac]
  exact hE i

/-- Proposition 6.16 of paper 1. -/
public theorem secondOrder : SecondOrder.Stmt := by
  intro η
  obtain ⟨u₀, θ, C₀, c₀, c₁, hu₀, hθ, hC₀, h⟩ :=
    Observation.weakRadiusMeasurements _ (isObservationLaw_dirac one_pos) η
  refine ⟨u₀, θ, C₀, c₀, c₁, hu₀, hθ, hC₀, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u g
  obtain ⟨hg, hN, hVQ, hc⟩ := h Ω P l ξ hξ hl hlt d v hw μ hμ
  have hge : g = 2 * Real.pi * Observation.measuredCoupling (Measure.dirac 1) η d v μ P ξ :=
    measuredCoupling_eq η d v μ P ξ
  refine ⟨?_, hN, ?_, ?_⟩
  · rw [hge]
    exact mul_pos (by positivity) hg
  · rw [pointVariance_eq_dirac, measuredNoise_eq_dirac]
    exact hVQ
  · rw [hge]
    exact hc

/-- Proposition 6.17 of paper 1. -/
public theorem summationOverScales : SummationOverScales.Stmt := by
  intro θ C₀ c₀ c₁ hθ hC₀
  obtain ⟨u₀, C', hu₀, hC', hsum⟩ :=
    KPZ.sumInverseCouplingStepErrors 2 θ C₀ c₀ c₁ one_lt_two hθ hC₀
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπ1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨u₀, C' / (2 * Real.pi), hu₀, by positivity, ?_⟩
  intro η ε L v hε hεL _ g i j hij R u huj hujle hRL h
  let b := 1 / cutoffCoupling η v
  have hu (k : ℕ) : u k = (b - k * Real.log 2 / (2 * Real.pi))⁻¹ := by
    simp only [u, R, runningCoupling, b]
    rw [mul_div_cancel_left₀ _ hε.ne', Real.log_pow]
    ring
  let g' := fun k => g k / (2 * Real.pi)
  have hg' (k : ℕ) : 2 * Real.pi * g' k = g k := by
    simp only [g']
    field_simp
  have hjp : 0 < b - j * Real.log 2 / (2 * Real.pi) := by
    rw [hu] at huj
    exact inv_pos.mp huj
  have key := hsum ε L b hε hεL g' i j hij hjp (by beta_reduce; rw [← hu]; exact hujle) hRL
    (fun k hk => ⟨div_pos (h k hk).1 hπ, by beta_reduce; rw [hg', ← hu]; exact (h k hk).2⟩)
  have hterm (k : ℕ) : |(g' (k + 1))⁻¹ - (g' k)⁻¹ + Real.log 2| =
      2 * Real.pi * |(g (k + 1))⁻¹ - (g k)⁻¹ + Real.log 2 / (2 * Real.pi)| := by
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ]
    congr 1
    simp only [g', inv_div]
    field_simp
  simp only [hterm, ← Finset.mul_sum] at key
  have hj : j ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩
  have hgj : 0 < g j := (h j hj).1
  have hg'j : g' j ≤ g j := div_le_self hgj.le hπ1
  rw [div_mul_eq_mul_div, le_div_iff₀ hπ, mul_comm]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hC'.le)
  gcongr

end KPZ.Weak
