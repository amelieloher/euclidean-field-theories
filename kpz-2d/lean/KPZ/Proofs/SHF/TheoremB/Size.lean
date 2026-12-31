module

public import KPZ.Statements.SHF.Coupling
public import KPZ.Defs.Strong.Units
import KPZ.Proofs.SHF.TheoremB.Prelimit
import KPZ.Proofs.SHF.Transfer.Unconditional
import KPZ.Proofs.SHF.LimitPoints.Seq
import KPZ.Proofs.SHF.LimitPoints.SeqScale
import KPZ.Proofs.SHF.Scaling

/-!
# The size of the fluctuations along the subsequence (for Theorem B(iii), (iv))

* `scatteringLength_eq`: `R̄ = e^{I_ρ} R_*(θ)` (`01-introduction.tex:172-176`).
* `flowSize_dilate_one`: `A^{dilate R Z}_{R²}(T) = A^Z_1(T/R²)` (Lemma 2.2; copied from the
  file `Fluctuations/TheoremC/Units.lean`).
* `exists_size_tendsto`: along the subsequence there are plane noises for which the size
  `A_{v_k}(T)` of paper 2 (Definition 1.1, units of `R_*`) tends to `A_θ(R_*(θ)² T)` of the flow
  `Z^1` of the two-future limit: Proposition 2.4(i) (`transfer_partSequence`) applied to the
  reference kernels, which converge to `dilate R_*(θ)⁻¹ Z^1` (`flowTendsto_ref`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremBProof

/-- `R̄ = e^{I_ρ} R_*(θ)`. -/
public theorem scatteringLength_eq (η : Mollifier) (θ : ℝ) :
    scatteringLength θ = Real.exp (interactionLog η) * unitLength η θ := by
  rw [scatteringLength, unitLength, thetaStar, tuningConst, ← Real.exp_add]
  have h : interactionLog η + (-(2 * (Real.eulerMascheroniConstant - Real.log 2 + interactionLog η)) -
      θ) / 2 = Real.log 2 + -Real.eulerMascheroniConstant + -θ / 2 := by ring
  rw [h, Real.exp_add, Real.exp_add, Real.exp_log two_pos]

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

/-- The gain at the smoothing time `R²` (copied from SHF-P52). -/
theorem flowGain_dilate_one (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    flowGain (dilate R Z) (R ^ 2) 0 T 0 0 = flowGain Z 1 0 (T / R ^ 2) 0 0 := by
  rw [flowGain_dilate Z hR (by positivity), div_self (pow_ne_zero 2 hR.ne'), zero_div,
    smul_zero]

/-- The size in the new units: `A^{dilate R Z}_{R²}(T) = A^Z_1(T/R²)` (copied from SHF-P52). -/
public theorem flowSize_dilate_one (P : Measure Ω) (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    flowSize P (dilate R Z) (R ^ 2) T = flowSize P Z 1 (T / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hc : 2 * R ^ 2 < T ↔ 2 * 1 < T / R ^ 2 := by
    rw [lt_div_iff₀ hR2]
    constructor <;> intro h <;> linarith
  unfold flowSize
  rw [flowGain_dilate_one Z hR]
  simp only [hc]

/-- **The sizes of paper 2 converge to the size of the limit flow.** -/
public theorem exists_size_tendsto {η : Mollifier} {θ : ℝ}
    {S : TwoFutureSequence η (unitLength η θ)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν1 ν2 : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (hTF : TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ) :
    ∃ N : NoiseSequence, ∀ T : ℝ,
      Tendsto (fun k => Strong.size η (S.v (φ k)) (N.P k) (N.ξ k) T) atTop
        (𝓝 (flowSize P Z1 (unitLength η θ ^ 2) (unitLength η θ ^ 2 * T))) := by
  obtain ⟨⟨⟨-, hLA, -⟩, -⟩, hTwo, -, -⟩ := hTF
  obtain ⟨N, hN⟩ := hLA
  have hU : 0 < unitLength η θ := Real.exp_pos _
  have hψ : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hc : IsCriticalSequence η θ (S.eps ∘ φ) (S.v ∘ φ) :=
    { eps_pos := fun k => S.eps_pos _
      v_pos := fun k => S.v_pos _
      tendsto_eps := S.tendsto_eps.comp hψ
      tendsto_length := by
        simp only [Function.comp_apply, S.length_eq]; exact tendsto_const_nhds }
  have href := LimitPointsProof.flowTendsto_ref hc N hN
  have hrand : IsRandomFlow (dilate (unitLength η θ)⁻¹ Z1) :=
    LimitPointsProof.isRandomFlow_dilate hTwo.random_one (inv_ne_zero hU.ne')
  have htr := transfer_partSequence η (S.v ∘ φ) (fun k => S.v_pos _)
    ((tendsto_v S.toStationarySequence).comp hψ) N Ω P (dilate (unitLength η θ)⁻¹ Z1) hrand href
  have hZ1 : Z1 = dilate (unitLength η θ) (dilate (unitLength η θ)⁻¹ Z1) := by
    rw [dilate_dilate, mul_inv_cancel₀ hU.ne', dilate_one]
  refine ⟨N, fun T => ?_⟩
  have hfs : flowSize P Z1 (unitLength η θ ^ 2) (unitLength η θ ^ 2 * T) = flowSize P (dilate (unitLength η θ)⁻¹ Z1) 1 T := by
    conv_lhs => rw [hZ1]
    rw [flowSize_dilate_one P _ hU, mul_div_cancel_left₀ _ (pow_ne_zero 2 hU.ne')]
  rw [hfs]
  by_cases hT : T < 2
  · have h1 : flowSize P (dilate (unitLength η θ)⁻¹ Z1) 1 T = 1 := by
      unfold flowSize; rw [ite_eq_right_iff.2 (fun h => absurd h (by linarith))]
    rw [h1]
    refine tendsto_const_nhds.congr fun k => ?_
    unfold Strong.size; rw [ite_eq_left_iff.2 (fun h => absurd hT h)]
  · have h2 := ((htr.1 T (not_lt.1 hT)).2.1)
    refine h2.congr fun k => ?_
    unfold Strong.size; rw [ite_eq_right_iff.2 (fun h => absurd h hT)]
    rfl

end KPZ.SHF.TheoremBProof
