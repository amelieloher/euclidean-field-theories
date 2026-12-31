module

public import Phi44.Proofs.P1.OU.RescaledIncrement

/-!
# The Kolmogorov bound for the rescaled tested path

Theorem D, Step 1 (paper line 4946): the hypothesis `𝔼‖X_t − X_s‖⁴ ≤ C |t−s|²` of
`ou_tendstoInDistribution_of_moments_charFun` for the path `t ↦ (Φ_R(t)[fⱼ])ⱼ`, with a constant that
does not depend on `R > 0`.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Phi44.Proofs

/-- The constant `∑ⱼ ouGauss4 · (2‖fⱼ‖²_{L²})²` in the fourth-moment bound for increments. -/
@[expose] public noncomputable def ouFourthConst {n : ℕ} (f : Fin n → SchwartzTestFn) : ℝ≥0∞ :=
  ∑ j, ouGauss4 * (ENNReal.ofReal (2 * ∫ y : Space, f j y ^ 2)) ^ 2

public theorem ouFourthConst_lt_top {n : ℕ} (f : Fin n → SchwartzTestFn) : ouFourthConst f < ∞ :=
  ENNReal.sum_lt_top.2 fun _ _ => ENNReal.mul_lt_top ouGauss4_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-- The path `t ↦ (Φ_R(t)[fⱼ])ⱼ` evaluated at a time, when it is continuous. -/
public theorem ou_rescaledPath_apply {Ω : Type*} {φ : ℝ → Ω → Field} {R : ℝ} {n : ℕ}
    {f : Fin n → SchwartzTestFn} {ω : Ω}
    (hc : Continuous fun t : ℝ≥0 => fun j => rescaledTested φ R (f j) t ω) (t : ℝ≥0) (j : Fin n) :
    (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f ω) t j = rescaledTested φ R (f j) t ω := by
  unfold rescaledPath toPath
  erw [dite_eq_left hc]
  rfl

/-- **Kolmogorov bound for the rescaled path**, uniform in `R > 0`. -/
public theorem ou_rescaledPath_h4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m g : ℝ} {μ : Measure Field} {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → Field} (hφ : IsLangevinSolution m g μ ξ φ P) (hrev : IsReversibleProcess φ P)
    {n : ℕ} (f : Fin n → SchwartzTestFn) {R : ℝ} (hR : 0 < R)
    (hreg : ∀ j, ∀ᵐ ω ∂P, (∀ u : ℝ, 0 ≤ u →
        Integrable (fun y : Space => f j y * (R * φ (R ^ 2 * u) ω (floorSite R y)))) ∧
      Continuous fun t : ℝ≥0 => rescaledTested φ R (f j) t ω)
    (hXm : AEMeasurable (fun ω => (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f ω)) P)
    (s t : ℝ≥0) :
    ∫⁻ ω, ‖(show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f ω) t -
        (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f ω) s‖ₑ ^ 4 ∂P ≤
      ouFourthConst f * edist s t ^ 2 := by
  refine ou_rescaledPath_increment_fourth hφ hrev f hR (fun j => (hreg j).mono fun ω h => h.1)
    (fun ω => (show C(ℝ≥0, Fin n → ℝ) from rescaledPath φ R f ω)) hXm ?_ s t
  have hAll := ae_all_iff.2 fun j => hreg j
  filter_upwards [hAll] with ω hω t j
  exact ou_rescaledPath_apply (continuous_pi fun j => (hω j).2) t j

end Phi44.Proofs
