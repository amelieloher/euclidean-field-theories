module

public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Scaling

/-!
# Theorem C of the SHF paper: the change of units (e.dict.theta)

Source: `paper-shf/sections/06-fluctuations.tex:4-7` ((e.dict.theta)): for `R_* = R_*(θ)`,
`G^{θ,R_*²}_{s,t}(x,y) = G^*_{s/R_*², t/R_*²}(x/R_*, y/R_*)`, `A_θ(T) = A_*(T/R_*²)`,
`𝔯_θ(T) = R_* 𝔯_*(T/R_*²)`, `γ_* T/R_*² = γ₀ e^θ T`.

A θ-limit point is by definition `dilate R_* Z₀` of a reference limit point `Z₀` on the same space
(`KPZ.SHF.IsLimitPoint`), so the dictionary holds pathwise, by Lemma 2.2
(`KPZ.SHF.scaling_partKernel`), for every smoothing time `b > 0`:

* `flowGain_dilate`: `G^{dilate R Z, b}_{s,t}(x,y) = G^{Z, b/R²}_{s/R², t/R²}(x/R, y/R)`;
* `flowSize_dilate`, `flowRadius_dilate`: `A` and `𝔯` in the new units;
* `flowFreeEnergy_dilate`: `γ` in the new units, given that the free energy of `Z` is a limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF.TheoremCProof

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The gain in the new units.** -/
theorem flowGain_dilate (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 < b) (s t : ℝ)
    (x y : Plane) :
    flowGain (dilate R Z) b s t x y =
      flowGain Z (b / R ^ 2) (s / R ^ 2) (t / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) := by
  funext ω
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have h := (scaling_partKernel Ω Z R (b / R ^ 2) (s / R ^ 2) (t / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) ω
    hR (div_pos hb (by positivity))).2
  rw [h, mul_div_cancel₀ _ hR2, mul_div_cancel₀ _ hR2, mul_div_cancel₀ _ hR2, smul_smul,
    smul_smul, mul_inv_cancel₀ hR.ne', one_smul, one_smul]

/-- The gain at the smoothing time `R² b`. -/
theorem flowGain_dilate_sq (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 < b) (s t : ℝ)
    (x y : Plane) :
    flowGain (dilate R Z) (R ^ 2 * b) s t x y =
      flowGain Z b (s / R ^ 2) (t / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) := by
  rw [flowGain_dilate Z hR (by positivity), mul_div_cancel_left₀ _ (pow_ne_zero 2 hR.ne')]

/-- **The size in the new units**: `A^{dilate R Z}_{R²b}(T) = A^Z_b(T/R²)`. -/
theorem flowSize_dilate (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ} (hb : 0 < b)
    (T : ℝ) : flowSize P (dilate R Z) (R ^ 2 * b) T = flowSize P Z b (T / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hc : 2 * (R ^ 2 * b) < T ↔ 2 * b < T / R ^ 2 := by
    rw [lt_div_iff₀ hR2]
    constructor <;> intro h <;> linarith
  unfold flowSize
  rw [flowGain_dilate_sq Z hR hb, zero_div, smul_zero]
  simp only [hc]

/-- **The radius in the new units**: `𝔯^{dilate R Z}_{R²b}(T) = R 𝔯^Z_b(T/R²)`. -/
theorem flowRadius_dilate (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ}
    (hb : 0 < b) (T : ℝ) :
    flowRadius P (dilate R Z) (R ^ 2 * b) T = R * flowRadius P Z b (T / R ^ 2) := by
  unfold flowRadius
  rw [flowSize_dilate P Z hR hb, show T * flowSize P Z b (T / R ^ 2) =
      R ^ 2 * (T / R ^ 2 * flowSize P Z b (T / R ^ 2)) by
    field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]

/-- **The free energy in the new units**, when the free energy of `Z` is a limit:
`γ^{dilate R Z}_{R²b} = γ^Z_b / R²`. -/
theorem flowFreeEnergy_dilate (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {b : ℝ}
    (hb : 0 < b) {γ : ℝ}
    (hγ : Tendsto (fun T : ℝ => (∫ ω, flowGain Z b 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ)) :
    flowFreeEnergy P (dilate R Z) (R ^ 2 * b) = γ / R ^ 2 := by
  have hR2 : 0 < R ^ 2 := by positivity
  unfold flowFreeEnergy
  refine Tendsto.limUnder_eq ?_
  have hlim : Tendsto (fun T : ℝ => (∫ ω, flowGain Z b 0 (T / R ^ 2) 0 0 ω ∂P) / (T / R ^ 2) /
      R ^ 2) atTop (𝓝 (γ / R ^ 2)) :=
    (hγ.comp (tendsto_id.atTop_div_const hR2)).div_const _
  refine hlim.congr fun T => ?_
  rw [flowGain_dilate_sq Z hR hb, zero_div, smul_zero, div_div, div_mul_cancel₀ _ hR2.ne']

/-- `R_*(θ)² = e^{θ_* - θ}`. -/
theorem unitLength_sq (η : Mollifier) (θ : ℝ) :
    unitLength η θ ^ 2 = Real.exp (thetaStar η - θ) := by
  rw [unitLength, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem unitLength_pos (η : Mollifier) (θ : ℝ) : 0 < unitLength η θ := Real.exp_pos _

/-- **`γ₀ e^θ T = γ_* T/R_*²`** for a θ-limit point `dilate R_* Z₀`. -/
theorem gammaZero_dilate (η : Mollifier) (θ : ℝ) (P : Measure Ω) (Z₀ : Flow Ω) {γ : ℝ}
    (hγ : Tendsto (fun T : ℝ => (∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ)) (T : ℝ) :
    gammaZero η θ P (dilate (unitLength η θ) Z₀) * Real.exp θ * T =
      γ * (T / unitLength η θ ^ 2) := by
  have hR := unitLength_pos η θ
  have h := flowFreeEnergy_dilate P Z₀ hR one_pos hγ
  rw [mul_one] at h
  rw [gammaZero, h, Real.exp_neg]
  have := Real.exp_pos θ
  have : 0 < unitLength η θ ^ 2 := by positivity
  field_simp

theorem flowGain_dilate_one (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (s t : ℝ) (x y : Plane) :
    flowGain (dilate R Z) (R ^ 2) s t x y =
      flowGain Z 1 (s / R ^ 2) (t / R ^ 2) (R⁻¹ • x) (R⁻¹ • y) := by
  simpa only [mul_one] using flowGain_dilate_sq Z hR one_pos s t x y

theorem flowSize_dilate_one (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    flowSize P (dilate R Z) (R ^ 2) T = flowSize P Z 1 (T / R ^ 2) := by
  simpa only [mul_one] using flowSize_dilate P Z hR one_pos T

theorem flowRadius_dilate_one (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    flowRadius P (dilate R Z) (R ^ 2) T = R * flowRadius P Z 1 (T / R ^ 2) := by
  simpa only [mul_one] using flowRadius_dilate P Z hR one_pos T

end KPZ.SHF.TheoremCProof
