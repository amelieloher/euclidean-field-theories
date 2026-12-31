module

public import KPZ.Statements.SHF.Coupling
import KPZ.Proofs.SHF.TheoremB.Prelimit
import KPZ.Proofs.SHF.TheoremB.Size
import KPZ.Proofs.Strong.Measurements.AllScales

/-!
# Theorem B(iv) of the SHF paper, and `g_R > 0`

Source: `paper-shf/sections/05-coupling.tex:125` (Part (iv)). In units of `R_*(θ)`,
Corollary 1.3 of paper 2 (`KPZ.Strong.allScales`, with `V = 1`) for `(ε_k, v_k, L_k)` gives
`|1/g^{(k)}_R - ((2π)⁻¹ log(R_*(θ)/R))_+| ≤ C` for large `k` (its conditions on `L_k` hold for
large `k`: `L_k → ∞` and the sizes `A_{v_k}` converge, `exists_size_tendsto`). So `g^{(k)}_R` is
bounded below, `g_R > 0`, and the bound passes to the limit. `R̄ = e^{I_ρ} R_*(θ)` changes the
positive part by at most `|I_ρ|/(2π)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremBProof

/-- `1/v_k - (2π)⁻¹ log(R/ε_k) = (2π)⁻¹ log(R_*(θ)/R)`. -/
public theorem window_eq {η : Mollifier} {θ : ℝ} (S : StationarySequence η (unitLength η θ)) (k : ℕ)
    {R : ℝ} (hR : 0 < R) :
    1 / S.v k - (2 * Real.pi)⁻¹ * Real.log (R / S.eps k) =
      (2 * Real.pi)⁻¹ * Real.log (unitLength η θ / R) := by
  have hε := S.eps_pos k
  have hU : 0 < unitLength η θ := Real.exp_pos _
  rw [inv_v_eq S k, Real.log_div hU.ne' hε.ne', Real.log_div hR.ne' hε.ne',
    Real.log_div hU.ne' hR.ne']
  ring

/-- **Theorem B(iv), with `g_R > 0`.** -/
public theorem partIV (h53 : MeasurementLimits.Stmt) (η : Mollifier) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ),
    StrictMono φ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ → ∀ R : ℝ, 0 < R →
      0 < limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R ∧
      |1 / limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R -
        max ((2 * Real.pi)⁻¹ * Real.log (scatteringLength θ / R)) 0| ≤ C := by
  obtain ⟨CA, hCA1, hAS⟩ := Strong.AllScales.proof η 1 one_pos
  refine ⟨CA + (2 * Real.pi)⁻¹ * |interactionLog η|, ?_, ?_⟩
  · have : 0 ≤ (2 * Real.pi)⁻¹ * |interactionLog η| := by positivity
    linarith
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hTF R hR
  obtain ⟨m, μ, hμ, N, -, -, -, hg⟩ := exists_prelimit h53 hφ hTF hR
  obtain ⟨N', hsize⟩ := exists_size_tendsto hφ hTF
  have hU : 0 < unitLength η θ := Real.exp_pos _
  set a := max ((2 * Real.pi)⁻¹ * Real.log (unitLength η θ / R)) 0 with ha
  set g := limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R with hgdef
  set gk := fun k => Weak.measuredCoupling η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k)
    (N.P k) (N.ξ k) with hgk
  -- the parameters along the shifted subsequence
  have hψ : Tendsto (fun k => φ (k + m)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  have hv : Tendsto (fun k => S.v (φ (k + m))) atTop (𝓝 0) :=
    (tendsto_v S.toStationarySequence).comp hψ
  have heps : Tendsto (fun k => S.eps (φ (k + m))) atTop (𝓝 0) := S.tendsto_eps.comp hψ
  have hside : Tendsto (fun k => S.side (φ (k + m))) atTop atTop := S.tendsto_side.comp hψ
  have hA := (hsize ((R / unitLength η θ) ^ 2)).comp (tendsto_add_atTop_nat m)
  set Ainf := flowSize P Z1 (unitLength η θ ^ 2) (unitLength η θ ^ 2 * (R / unitLength η θ) ^ 2)
  set K := CA * unitLength η θ * Real.sqrt ((R / unitLength η θ) ^ 2 * (Ainf + 1))
  have hev : ∀ᶠ k in atTop, S.v (φ (k + m)) ≤ 1 ∧ S.eps (φ (k + m)) ≤ R ∧
      CA * R ≤ S.side (φ (k + m)) ∧ K ≤ S.side (φ (k + m)) ∧
      Strong.size η (S.v (φ (k + m))) (N'.P (k + m)) (N'.ξ (k + m)) ((R / unitLength η θ) ^ 2) ≤ Ainf + 1 :=
    (hv.eventually (ge_mem_nhds one_pos)).and <| (heps.eventually (ge_mem_nhds hR)).and <|
      (hside.eventually_ge_atTop _).and <| (hside.eventually_ge_atTop _).and <|
        hA.eventually (ge_mem_nhds (lt_add_one _))
  have hk : ∀ᶠ k in atTop, 0 < gk k ∧ |(gk k)⁻¹ - a| ≤ CA := by
    filter_upwards [hev] with k ⟨hv1, hεR, hL1, hL2, hAk⟩
    have hRs : Strong.starRadius (S.v (φ (k + m))) (S.eps (φ (k + m))) = unitLength η θ := S.length_eq _
    have h := hAS (N'.Ω (k + m)) (N'.P (k + m)) (N'.ξ (k + m)) (N'.white (k + m)).toIsWhiteNoise
      _ (N.Ω k) (N.P k) (N.ξ k) (N.white k) (S.v (φ (k + m))) (S.eps (φ (k + m))) R
      (S.side (φ (k + m))) (S.v_pos _) hv1 (S.eps_pos _) hεR rfl
      (fun _ => hL1) (fun _ => by
        rw [hRs]
        refine le_trans ?_ hL2
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hAk (sq_nonneg _))) (by positivity))
      (μ k) (hμ k)
    rw [window_eq S.toStationarySequence _ hR] at h
    exact h
  -- the limit is positive
  have hlow : ∀ᶠ k in atTop, (CA + a)⁻¹ ≤ gk k := by
    filter_upwards [hk] with k ⟨hpos, habs⟩
    have h1 : (gk k)⁻¹ ≤ CA + a := by linarith [(abs_le.1 habs).2]
    have h2 : 0 < (gk k)⁻¹ := inv_pos.2 hpos
    calc (CA + a)⁻¹ ≤ ((gk k)⁻¹)⁻¹ := inv_anti₀ h2 h1
      _ = gk k := inv_inv _
  have ha0 : 0 ≤ a := le_max_right _ _
  have hgpos : 0 < g := lt_of_lt_of_le (inv_pos.2 (by linarith)) (ge_of_tendsto hg hlow)
  refine ⟨hgpos, ?_⟩
  have hinv : Tendsto (fun k => |(gk k)⁻¹ - a|) atTop (𝓝 |g⁻¹ - a|) :=
    ((hg.inv₀ hgpos.ne').sub_const a).abs
  have hlim : |g⁻¹ - a| ≤ CA := le_of_tendsto hinv (hk.mono fun k hk => hk.2)
  have hlog : Real.log (scatteringLength θ / R) = interactionLog η + Real.log (unitLength η θ / R) := by
    rw [scatteringLength_eq η θ, mul_div_assoc, Real.log_mul (Real.exp_pos _).ne'
      (div_pos hU hR).ne', Real.log_exp]
  have hmax : |a - max ((2 * Real.pi)⁻¹ * Real.log (scatteringLength θ / R)) 0| ≤
      (2 * Real.pi)⁻¹ * |interactionLog η| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [hlog, mul_add, sub_add_cancel_right, abs_neg, abs_mul,
      abs_of_pos (inv_pos.2 (by positivity))]
  calc |1 / g - max ((2 * Real.pi)⁻¹ * Real.log (scatteringLength θ / R)) 0|
      ≤ |g⁻¹ - a| + |a - max ((2 * Real.pi)⁻¹ * Real.log (scatteringLength θ / R)) 0| := by
        rw [one_div]; exact abs_sub_le _ _ _
    _ ≤ CA + (2 * Real.pi)⁻¹ * |interactionLog η| := add_le_add hlim hmax

end KPZ.SHF.TheoremBProof
