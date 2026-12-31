module

public import SigmaModel.Proofs.Cost.ExteriorTwo.ConditionalPairing
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Statements.FormCalc.Subdivision
import Mathlib.Tactic.Positivity

/-! The exterior Cauchy--Schwarz and conditional tower in L4860–L4865. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostExteriorTwo

open Bg FormCalc

/-- Exterior averaging of a localised dual bound. The weight is constant on each fibre. -/
theorem average_weighted_localisation {n t w : ℕ} (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site t w)) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β Q) = μ) {J : Type} [Fintype J]
    (v : Config (Site t w) n → ℝ) (hvm : Measurable v) (hv : ∀ η, 0 ≤ v η)
    (hvB : ∃ M, ∀ η, v η ≤ M)
    (hvext : ∀ η η', (∀ x ∉ Q, η x = η' x) → v η = v η')
    (g : J → Config (Site t w) n → ℝ) (hg : ∀ i, Integrable (g i) μ)
    (hg₀ : ∀ i η, 0 ≤ g i η)
    (e : Config (Site t w) n → ℝ≥0∞) (he : AEMeasurable e μ)
    (heB : ∫⁻ η, e η ∂μ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (f : Config (Site t w) n → ℝ)
    (hpoint : ∀ᵐ η ∂μ, e η ≠ ⊤ →
      ENNReal.ofReal (‖f η‖ ^ 2) ≤
        ENNReal.ofReal (C * ∑ i, ∫ q, g i (glue Q q η) ∂condLaw β Q η) * e η) :
    |∫ η, Real.sqrt (v η) * f η ∂μ| ≤ Real.sqrt (C * ∑ i, ∫ η, v η * g i η ∂μ) := by
  let a (η : Config (Site t w) n) := C * ∑ i, ∫ q,
    v (glue Q q η) * g i (glue Q q η) ∂condLaw β Q η
  have ha₀ (η : Config (Site t w) n) : 0 ≤ a η :=
    mul_nonneg hC (Finset.sum_nonneg fun i _ => integral_nonneg fun q =>
      mul_nonneg (hv _) (hg₀ i _))
  obtain ⟨M, hM⟩ := hvB
  have hvg (i : J) : Integrable (fun η => v η * g i η) μ := by
    have hvb : ∀ η, ‖v η‖ ≤ M := fun η => by rw [Real.norm_of_nonneg (hv η)]; exact hM η
    exact (hg i).bdd_mul hvm.aestronglyMeasurable (Filter.Eventually.of_forall hvb)
  have hfub (i : J) := CondLawFubini.proof n t w hn β μ Q hμ ℝ _ (hvg i)
  have hai : Integrable a μ := (integrable_finsetSum _ (fun i _ => (hfub i).2.1)).const_mul C
  have haeq : ∫ η, a η ∂μ = C * ∑ i, ∫ η, v η * g i η ∂μ := by
    rw [show a = fun η => C * ∑ i, ∫ q, v (glue Q q η) * g i (glue Q q η)
        ∂condLaw β Q η from rfl, integral_const_mul,
      integral_finsetSum _ (fun i _ => (hfub i).2.1)]
    simp_rw [(hfub _).2.2]
  let F (η : Config (Site t w) n) := Real.sqrt (v η) * f η
  have hpoint' : ∀ᵐ η ∂μ, e η ≠ ⊤ →
      ENNReal.ofReal (‖F η‖ ^ 2) ≤ ENNReal.ofReal (a η) * e η := by
    filter_upwards [hpoint] with η hη hfin
    have hvq (q : Config Q n) : v (glue Q q η) = v η :=
      hvext _ _ fun x hx => glue_of_notMem q η hx
    have hA : a η = v η * (C * ∑ i, ∫ q, g i (glue Q q η) ∂condLaw β Q η) := by
      simp only [a, hvq, integral_const_mul, ← Finset.mul_sum]
      ring
    have hs : ‖F η‖ ^ 2 = v η * ‖f η‖ ^ 2 := by
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hv η)]
    rw [hs, hA, ENNReal.ofReal_mul (hv η), ENNReal.ofReal_mul (hv η), mul_assoc]
    exact mul_le_mul_right (hη hfin) _
  change ‖∫ η, F η ∂μ‖ ≤ _
  rw [← haeq]
  by_cases hF : Integrable F μ
  · simpa only [Real.sqrt_one, mul_one] using average_dual hai ha₀ he hF zero_le_one
      (by simpa using heB) hpoint'
  · rw [integral_undef hF, norm_zero]
    exact Real.sqrt_nonneg _

end SigmaModel.CostExteriorTwo
