module

public import KPZ.Defs.SHF.Measurements
public import KPZ.Defs.SHF.Stationary
import KPZ.Proofs.SHF.TheoremB.Measurability
import KPZ.Proofs.SHF.Measurements.Futures
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# The covariance `κ_T` as a function of the point (Theorem B(i))

* `aestronglyMeasurable_futureCovariance`: `y ↦ κ_T(y)` is a.e. strongly measurable when the two
  random measures are a.e. measurable (joint measurability of `F_b`, `Measurability.lean`).
* `integrable_futureCovariance`: a measurable `κ` with `0 ≤ κ(y) ≤ K (1 + |y|/R)^{-3}` is
  integrable on the plane.
* `aemeasurable_future_two`: the second future of `IsTwoFutures` is a.e. measurable.
* `integrable_future_product`: the product of the differences of the two futures is integrable
  when the first future is square integrable at `0` and `y`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremBProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `y ↦ κ_T(y)` is a.e. strongly measurable. -/
public theorem aestronglyMeasurable_futureCovariance {ν1 ν2 : Ω → Measure Plane}
    (h1 : AEMeasurable ν1 P) (h2 : AEMeasurable ν2 P) (b : ℝ) :
    AEStronglyMeasurable (fun y => futureCovariance P ν1 ν2 b y) volume := by
  have hG := measurable_measureHeight_uncurry b
  have hq : Measure.QuasiMeasurePreserving (Prod.snd : Plane × Ω → Ω) ((volume : Measure Plane).prod P) P :=
    Measure.quasiMeasurePreserving_snd
  have hm1 : AEMeasurable (fun p : Plane × Ω => ν1 p.2) ((volume : Measure Plane).prod P) :=
    h1.comp_quasiMeasurePreserving hq
  have hm2 : AEMeasurable (fun p : Plane × Ω => ν2 p.2) ((volume : Measure Plane).prod P) :=
    h2.comp_quasiMeasurePreserving hq
  have hF : AEStronglyMeasurable (fun p : Plane × Ω =>
      (measureHeight b (ν1 p.2) 0 - measureHeight b (ν2 p.2) 0) *
        (measureHeight b (ν1 p.2) p.1 - measureHeight b (ν2 p.2) p.1))
      ((volume : Measure Plane).prod P) := by
    have a10 := hG.comp_aemeasurable (hm1.prodMk (aemeasurable_const (b := (0 : Plane))))
    have a20 := hG.comp_aemeasurable (hm2.prodMk (aemeasurable_const (b := (0 : Plane))))
    have a1y := hG.comp_aemeasurable (hm1.prodMk measurable_fst.aemeasurable)
    have a2y := hG.comp_aemeasurable (hm2.prodMk measurable_fst.aemeasurable)
    exact ((a10.sub a20).mul (a1y.sub a2y)).aestronglyMeasurable
  exact (hF.integral_prod_right').const_mul (1 / 2)

/-- A measurable `κ` with `0 ≤ κ(y) ≤ K (1 + |y|/R)^{-3}` is integrable on the plane. -/
public theorem integrable_of_decay {κ : Plane → ℝ} (hκ : AEStronglyMeasurable κ volume)
    {K R : ℝ} (hR : 0 < R) (hbd : ∀ y, 0 ≤ κ y ∧ κ y ≤ K * (1 + ‖y‖ / R) ^ (-3 : ℝ)) :
    Integrable κ := by
  have h2 : (Module.finrank ℝ Plane : ℝ) < 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hI : Integrable (fun x : Plane => (1 + ‖x‖) ^ (-(3 : ℝ))) volume :=
    integrable_one_add_norm h2
  have hI' : Integrable (fun y : Plane => K * (1 + ‖R⁻¹ • y‖) ^ (-(3 : ℝ))) volume :=
    (hI.comp_smul (inv_ne_zero hR.ne')).const_mul K
  refine hI'.mono' hκ (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hbd y).1]
  have hn : ‖R⁻¹ • y‖ = ‖y‖ / R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div]
  rw [hn, show (-(3 : ℝ)) = (-3 : ℝ) by norm_num]
  exact (hbd y).2

omit [IsProbabilityMeasure P] in
/-- The second future of `IsTwoFutures` is a.e. measurable. -/
public theorem aemeasurable_future_two {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {ν₀ : Ω₀ → Measure Plane} {Z : Flow Ω₀}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    {μ₀ : Ω → Measure Plane} {Z1 Z2 : Flow Ω} {ν1 ν2 : ℝ≥0 → Ω → Measure Plane}
    (h : IsTwoFutures P₀ ν₀ Z Ψ P μ₀ Z1 Z2 ν1 ν2) (hΨ : IsEvolutionMap Ψ) (t : ℝ≥0) :
    AEMeasurable (ν2 t) P := by
  have hW := MeasurementsProof.measurable_flowPairings_pi h.random_two
  exact ⟨_, (hΨ.measurable t).comp (h.measurable_start.prodMk hW), h.future_two t⟩

/-- The product `(F_b(ν^1,0) - F_b(ν^2,0)) (F_b(ν^1,y) - F_b(ν^2,y))` is integrable. -/
public theorem integrable_future_product {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    {Z1 Z2 : Flow Ω} {ν1 ν2 : ℝ≥0 → Ω → Measure Plane}
    (h : IsTwoFutures P (ν1 0) Z1 Ψ P (ν1 0) Z1 Z2 ν1 ν2) (hΨ : IsEvolutionMap Ψ)
    (t : ℝ≥0) (b : ℝ) (y : Plane)
    (h0 : MemLp (fun ω => measureHeight b (ν1 t ω) 0) 2 P)
    (hy : MemLp (fun ω => measureHeight b (ν1 t ω) y) 2 P) :
    Integrable (fun ω => (measureHeight b (ν1 t ω) 0 - measureHeight b (ν2 t ω) 0) *
      (measureHeight b (ν1 t ω) y - measureHeight b (ν2 t ω) y)) P := by
  obtain ⟨h20, h2y, -⟩ :=
    MeasurementsProof.futureCovariance_eq_condCov h.random_one h hΨ t b y h0 hy
  exact (h0.sub h20).integrable_mul (hy.sub h2y)

end KPZ.SHF.TheoremBProof
