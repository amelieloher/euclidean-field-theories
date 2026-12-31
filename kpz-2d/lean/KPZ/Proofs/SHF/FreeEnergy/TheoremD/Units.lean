module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.Scaling

/-!
# Theorem D of the SHF paper: the change of units (e.dict.theta)

Source: `paper-shf/sections/06-fluctuations.tex:4-7` ((e.dict.theta)): for `R_* = R_*(θ)`,
`G^{θ,R_*²}_{0,T}(0,0) = G^*_{0,T/R_*²}(0,0)`, `A_θ(T) = A_*(T/R_*²)`, and
`γ_* T/R_*² = γ₀ e^θ T`.

A θ-limit point is `dilate R_* Z₀` of a reference limit point `Z₀` (`KPZ.SHF.IsLimitPoint`), so
the dictionary holds pathwise, by Lemma 2.2 (`KPZ.SHF.scaling_partKernel`). The first lemmas are
copied from the file `Fluctuations/TheoremC/Units.lean`;
the rest are new:

* `gammaZero_thetaStar`: `γ₀ = e^{c_ρ} γ_*` for a reference limit point;
* `gammaZero_dilate_eq`: `γ₀` read from `dilate R_*(θ) Z₀` at `θ` is `γ₀` read from `Z₀` at `θ_*`;
* `gammaZero_mul_exp`: `γ₀ e^θ = γ_* / R_*(θ)²`;
* `measure_dilate_ball`: the mass of `B̄(x, r) × ℝ²` under a dilation.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremDProof

variable {Ω : Type} [MeasurableSpace Ω]

/-- The gain in the new units (copied from SHF-P52). -/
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

/-- The gain at the smoothing time `R²`: `G^{dilate R Z, R²}_{0,T}(0,0) = G^{Z,1}_{0,T/R²}(0,0)`. -/
theorem flowGain_dilate_one (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    flowGain (dilate R Z) (R ^ 2) 0 T 0 0 = flowGain Z 1 0 (T / R ^ 2) 0 0 := by
  rw [flowGain_dilate Z hR (by positivity), div_self (pow_ne_zero 2 hR.ne'), zero_div,
    smul_zero]

/-- The size in the new units: `A^{dilate R Z}_{R²}(T) = A^Z_1(T/R²)`. -/
theorem flowSize_dilate_one (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    flowSize P (dilate R Z) (R ^ 2) T = flowSize P Z 1 (T / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hc : 2 * R ^ 2 < T ↔ 2 * 1 < T / R ^ 2 := by
    rw [lt_div_iff₀ hR2]
    constructor <;> intro h <;> linarith
  unfold flowSize
  rw [flowGain_dilate_one Z hR]
  simp only [hc]

/-- The free energy in the new units, when the free energy of `Z` is a limit (copied from
SHF-P52, at `b = 1`). -/
theorem flowFreeEnergy_dilate_one (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) {γ : ℝ}
    (hγ : Tendsto (fun T : ℝ => (∫ ω, flowGain Z 1 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ)) :
    flowFreeEnergy P (dilate R Z) (R ^ 2) = γ / R ^ 2 := by
  have hR2 : 0 < R ^ 2 := by positivity
  unfold flowFreeEnergy
  refine Tendsto.limUnder_eq ?_
  have hlim : Tendsto (fun T : ℝ => (∫ ω, flowGain Z 1 0 (T / R ^ 2) 0 0 ω ∂P) / (T / R ^ 2) /
      R ^ 2) atTop (𝓝 (γ / R ^ 2)) :=
    (hγ.comp (tendsto_id.atTop_div_const hR2)).div_const _
  refine hlim.congr fun T => ?_
  rw [flowGain_dilate_one Z hR, div_div, div_mul_cancel₀ _ hR2.ne']

theorem unitLength_pos (η : Mollifier) (θ : ℝ) : 0 < unitLength η θ := Real.exp_pos _

/-- `R_*(θ)² = e^{θ_* - θ}`. -/
theorem unitLength_sq (η : Mollifier) (θ : ℝ) :
    unitLength η θ ^ 2 = Real.exp (thetaStar η - θ) := by
  rw [unitLength, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `R_*(θ_*) = 1`. -/
theorem unitLength_thetaStar (η : Mollifier) : unitLength η (thetaStar η) = 1 := by
  simp [unitLength]

/-- `γ₀ = e^{c_ρ} γ_*` for a flow read at `θ_*` (so `γ₀ e^{-c_ρ} = γ_*`). -/
theorem gammaZero_thetaStar (η : Mollifier) (P : Measure Ω) (Z₀ : Flow Ω) :
    gammaZero η (thetaStar η) P Z₀ = Real.exp (tuningConst η) * flowFreeEnergy P Z₀ 1 := by
  rw [gammaZero, unitLength_thetaStar, one_pow, thetaStar, neg_neg]

/-- `γ₀ e^{-c_ρ} = γ_*`. -/
theorem gammaZero_thetaStar_mul (η : Mollifier) (P : Measure Ω) (Z₀ : Flow Ω) :
    gammaZero η (thetaStar η) P Z₀ * Real.exp (-tuningConst η) = flowFreeEnergy P Z₀ 1 := by
  rw [gammaZero_thetaStar, mul_comm, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

/-- `γ₀ e^θ = γ_* / R_*(θ)²`. -/
theorem gammaZero_mul_exp (η : Mollifier) (θ : ℝ) (P : Measure Ω) (Z₀ : Flow Ω) :
    gammaZero η (thetaStar η) P Z₀ * Real.exp θ =
      flowFreeEnergy P Z₀ 1 / unitLength η θ ^ 2 := by
  rw [gammaZero_thetaStar, unitLength_sq, div_eq_mul_inv, ← Real.exp_neg, thetaStar]
  rw [mul_comm (Real.exp _) (flowFreeEnergy P Z₀ 1), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **`γ₀` does not depend on the parameter** at which a reference limit point is read:
`γ₀(dilate R_*(θ) Z₀, θ) = γ₀(Z₀, θ_*)`, when the free energy of `Z₀` is a limit. -/
theorem gammaZero_dilate_eq (η : Mollifier) (θ : ℝ) (P : Measure Ω) (Z₀ : Flow Ω) {γ : ℝ}
    (hγ : Tendsto (fun T : ℝ => (∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ)) :
    gammaZero η θ P (dilate (unitLength η θ) Z₀) = gammaZero η (thetaStar η) P Z₀ := by
  have hlim : flowFreeEnergy P Z₀ 1 = γ := by
    unfold flowFreeEnergy
    exact hγ.limUnder_eq
  have h := flowFreeEnergy_dilate_one P Z₀ (unitLength_pos η θ) hγ
  have hexp := gammaZero_mul_exp η θ P Z₀
  rw [hlim] at hexp
  rw [gammaZero, h, ← hexp, ← mul_assoc, mul_right_comm, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

omit [MeasurableSpace Ω] in
/-- **The mass of a disk under a dilation**: `(dilate a Y)_{0,s}(B̄(x, r) × ℝ²) =
a² Y_{0,s/a²}(B̄(x/a, r/a) × ℝ²)`. -/
theorem measure_dilate_ball (Y : Flow Ω) {a : ℝ} (ha : 0 < a) (s : ℝ) (ω : Ω) (x : Plane)
    (r : ℝ) :
    dilate a Y 0 s ω (Metric.closedBall x r ×ˢ Set.univ) =
      ENNReal.ofReal (a ^ 2) *
        Y 0 (s / a ^ 2) ω (Metric.closedBall (a⁻¹ • x) (r / a) ×ˢ Set.univ) := by
  simp only [dilate]
  rw [Measure.smul_apply, smul_eq_mul, zero_div,
    Measure.map_apply (by fun_prop) (measurableSet_closedBall.prod MeasurableSet.univ)]
  congr 2
  ext z
  simp only [Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall, Set.mem_univ, and_true]
  rw [dist_eq_norm, dist_eq_norm, show a • z.1 - x = a • (z.1 - a⁻¹ • x) by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul], norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, le_div_iff₀ ha, mul_comm]

end KPZ.SHF.TheoremDProof
