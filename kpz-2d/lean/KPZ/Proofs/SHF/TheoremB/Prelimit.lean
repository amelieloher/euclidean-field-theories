module

public import KPZ.Statements.SHF.Coupling
import KPZ.Proofs.SHF.TheoremB.Shift
import KPZ.Proofs.SHF.LimitPoints.SeqScale
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion

/-!
# The measurements of the mollified equations along the subsequence (for Theorem B)

`exists_prelimit`: from Proposition 5.3 (`MeasurementLimits.Stmt`), for every `R > 0` there are an
index `m`, stationary laws `μ_k` of `(ε_k/R, v_k, L_k/R)` and torus noises of side `L_k/R`
(`k = φ(j + m)`) along which the four measurements of paper 1 converge to `𝒩_R, 𝒱_R, 𝒬_R, g_R`.
Also the elementary facts on the parameters: `ε_k = R_*(θ) e^{-2π/v_k}`,
`1/v_k = (2π)⁻¹ log(R_*(θ)/ε_k)`, `v_k → 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremBProof

variable {η : Mollifier} {θ : ℝ}

/-- The data of Theorem A form a critical sequence. -/
public theorem isCriticalSequence (S : StationarySequence η (unitLength η θ)) :
    IsCriticalSequence η θ S.eps S.v where
  eps_pos := S.eps_pos
  v_pos := S.v_pos
  tendsto_eps := S.tendsto_eps
  tendsto_length := by simp only [S.length_eq]; exact tendsto_const_nhds

/-- `v_k → 0`. -/
public theorem tendsto_v (S : StationarySequence η (unitLength η θ)) :
    Tendsto S.v atTop (𝓝 0) :=
  LimitPointsProof.tendsto_v_of_critical (isCriticalSequence S)

/-- `ε_k = R_*(θ) e^{-2π/v_k}`. -/
public theorem eps_eq (S : StationarySequence η (unitLength η θ)) (k : ℕ) :
    S.eps k = unitLength η θ * refCutoff (S.v k) := by
  have h := LimitPointsProof.div_lengthOf (v := S.v k) (S.eps_pos k)
  rw [S.length_eq] at h
  have hU : 0 < unitLength η θ := Real.exp_pos _
  rw [← h]
  field_simp

/-- `1/v_k = (2π)⁻¹ log(R_*(θ)/ε_k)`. -/
public theorem inv_v_eq (S : StationarySequence η (unitLength η θ)) (k : ℕ) :
    1 / S.v k = (2 * Real.pi)⁻¹ * Real.log (unitLength η θ / S.eps k) := by
  have h := S.length_eq k
  have hε := S.eps_pos k
  have hv := S.v_pos k
  rw [lengthOf] at h
  have : unitLength η θ / S.eps k = Real.exp (2 * Real.pi / S.v k) := by
    rw [div_eq_iff hε.ne', mul_comm]; exact h.symm
  rw [this, Real.log_exp]
  field_simp

/-- A regular white noise on every torus of positive side. -/
theorem exists_regular (l : ℝ≥0∞) (hl : 0 < l) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsRegularWhiteNoise l ξ P := by
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := Foundations.whiteNoiseExists l hl
  obtain ⟨ζ, hζ, _⟩ := Foundations.regularVersion l Ω P ξ hξ
  exact ⟨Ω, mΩ, P, ζ, hP, hζ⟩

/-- A sequence of regular white noises on tori of positive sides. -/
noncomputable def torusNoises (side : ℕ → ℝ≥0∞) (hside : ∀ k, 0 < side k) :
    TorusNoiseSequence side where
  Ω k := (exists_regular (side k) (hside k)).choose
  m k := (exists_regular (side k) (hside k)).choose_spec.choose
  P k := (exists_regular (side k) (hside k)).choose_spec.choose_spec.choose
  prob k := (exists_regular (side k) (hside k)).choose_spec.choose_spec.choose_spec.choose_spec.1
  ξ k := (exists_regular (side k) (hside k)).choose_spec.choose_spec.choose_spec.choose
  white k := (exists_regular (side k) (hside k)).choose_spec.choose_spec.choose_spec.choose_spec.2

/-- **The prelimit measurements converge** (Proposition 5.3 from the index `m` on). -/
public theorem exists_prelimit (h53 : MeasurementLimits.Stmt)
    {S : TwoFutureSequence η (unitLength η θ)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν1 ν2 : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω}
    {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (hTF : TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ) {R : ℝ} (hR : 0 < R) :
    ∃ m : ℕ, ∃ μ : ℕ → Measure Height,
      (∀ k, IsStationaryLaw η (S.eps (φ (k + m)) / R) (S.v (φ (k + m)))
        (ENNReal.ofReal (S.side (φ (k + m)) / R)) (μ k)) ∧
      ∃ N : TorusNoiseSequence (fun k => ENNReal.ofReal (S.side (φ (k + m)) / R)),
      Tendsto (fun k => spread (μ k)) atTop (𝓝 (limitSpread P (ν1 0) R)) ∧
      Tendsto (fun k => Weak.pointVariance η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k)
        (N.P k) (N.ξ k)) atTop
        (𝓝 (limitVariance P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R)) ∧
      Tendsto (fun k => Weak.measuredNoise η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k)
        (N.P k) (N.ξ k)) atTop
        (𝓝 (limitNoise P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R)) ∧
      Tendsto (fun k => Weak.measuredCoupling η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k)
        (N.P k) (N.ξ k)) atTop
        (𝓝 (limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R)) := by
  -- the index from which `0 < ε_k ≤ L_k`
  have hψ : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hside : Tendsto (fun k => S.side (φ k)) atTop atTop := S.tendsto_side.comp hψ
  have heps : Tendsto (fun k => S.eps (φ k)) atTop (𝓝 0) := S.tendsto_eps.comp hψ
  have hev : ∀ᶠ k in atTop, S.eps (φ k) ≤ 1 ∧ 1 ≤ S.side (φ k) :=
    (heps.eventually (ge_mem_nhds one_pos)).and (hside.eventually_ge_atTop 1)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hev
  have hgood : ∀ k, S.eps (φ (k + m)) ≤ 1 ∧ 1 ≤ S.side (φ (k + m)) :=
    fun k => hm (k + m) (Nat.le_add_left m k)
  have hd : ∀ k, 0 < S.eps (φ (k + m)) / R := fun k => div_pos (S.eps_pos _) hR
  have hl : ∀ k, 0 < S.side (φ (k + m)) / R :=
    fun k => div_pos (one_pos.trans_le (hgood k).2) hR
  have hdl : ∀ k, ENNReal.ofReal (S.eps (φ (k + m)) / R) ≤
      ENNReal.ofReal (S.side (φ (k + m)) / R) := fun k =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((hgood k).1.trans (hgood k).2) hR.le)
  have hμ : ∀ k, ∃ μ : Measure Height, IsStationaryLaw η (S.eps (φ (k + m)) / R)
      (S.v (φ (k + m))) (ENNReal.ofReal (S.side (φ (k + m)) / R)) μ := fun k =>
    (Foundations.stationaryLaw η _ _ _ (hd k) (S.v_pos _).le (hdl k)
      ENNReal.ofReal_lt_top).exists
  choose μ hμ using hμ
  let N := torusNoises (fun k => ENNReal.ofReal (S.side (φ (k + m)) / R))
    (fun k => ENNReal.ofReal_pos.2 (hl k))
  obtain ⟨C, -, -, hC⟩ := h53 η
  have hφm : StrictMono fun k => φ (k + m) := hφ.comp fun _ _ h => Nat.add_lt_add_right h m
  have hconv := (hC θ S (fun k => φ (k + m)) hφm Ω P ν1 ν2 Z1 Z2 Ψ
    (twoFutureConclusions_shift hTF m) R hR).2.2.2.2 μ hμ N
  exact ⟨m, μ, hμ, N, hconv.1, hconv.2.2.1, hconv.2.2.2.1, hconv.2.2.2.2⟩

end KPZ.SHF.TheoremBProof
