module

public import KPZ.Statements.SHF.Coupling
public import KPZ.Proofs.SHF.TheoremB.Flow
import KPZ.Proofs.SHF.TheoremB.Prelimit
import KPZ.Proofs.SHF.TheoremB.Size
import KPZ.Proofs.SHF.TheoremB.PartIV
import KPZ.Proofs.Weak.Measurements
import KPZ.Proofs.Weak.TheoremA
import KPZ.Proofs.SHF.Coupling.RunningCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem B(ii) of the SHF paper: (e.B.meas) and (e.B.second)

Source: `paper-shf/sections/05-coupling.tex:102-111`. Let `C, 𝔠₀, 𝔠₁` and the threshold of paper 1,
Proposition 6.16 (`KPZ.Weak.secondOrder`), and `v₁` of Proposition 5.4 (the bridge
`KPZ.Weak.weakCoupling_of_runningCoupling` from the printed hypothesis `0 < u_R ≤ u⋆` to the Lean
form `WeakCoupling`). `u⋆` is at most half of both thresholds and
`u⋆ (1 + |𝔠₀| + |𝔠₁| + C) ≤ 1` (`05-coupling.tex:104`). For `0 < R ≤ R_e`, the running couplings
`u^{(k)}_R` of the mollified equations tend to `u_R` (Lemma 5.1(ii),
`runningCoupling_partLimit`, in units of `R_*(θ)`, where `R̄ = e^{I_ρ} R_*(θ)`), so for large `k`
Proposition 6.16 applies at the radius `R`, and its bounds pass to the limit with
Proposition 5.3 (the errors `(ε_k/R)^c`, `(R/L_k)^c` vanish). `g_R > 0` comes from Part (iv).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremBProof

/-- The prelimit running coupling at the radius `R` is that of the radius `R/R_*(θ)` in units of
`R_*(θ)`. -/
theorem weak_runningCoupling_eq {η : Mollifier} {θ : ℝ} (S : StationarySequence η (unitLength η θ))
    (k : ℕ) (R : ℝ) :
    Weak.runningCoupling η (S.v k) (S.eps k) R =
      Weak.runningCoupling η (S.v k) (refCutoff (S.v k)) (R / unitLength η θ) := by
  rw [Weak.runningCoupling, Weak.runningCoupling, eps_eq S k, div_div, mul_comm]

/-- `u^{(k)}_R → u_R` for `0 < R < R̄`. -/
theorem tendsto_weak_runningCoupling {η : Mollifier} {θ : ℝ}
    (S : StationarySequence η (unitLength η θ)) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {R : ℝ} (hR : 0 < R) (hRb : R < scatteringLength θ) :
    Tendsto (fun k => Weak.runningCoupling η (S.v (ψ k)) (S.eps (ψ k)) R) atTop
      (𝓝 (runningCoupling θ R)) := by
  have hU : 0 < unitLength η θ := Real.exp_pos _
  have hlt : R / unitLength η θ < Real.exp (interactionLog η) := by
    rw [div_lt_iff₀ hU, ← scatteringLength_eq]; exact hRb
  have h := (runningCoupling_partLimit η (fun k => S.v (ψ k)) (fun k => S.v_pos _)
    ((tendsto_v S).comp hψ) (R / unitLength η θ) (div_pos hR hU) hlt).2
  have he : Real.exp (interactionLog η) / (R / unitLength η θ) = scatteringLength θ / R := by
    rw [scatteringLength_eq]; field_simp
  rw [he] at h
  refine h.congr fun k => ?_
  exact (weak_runningCoupling_eq S (ψ k) R).symm

/-- **Theorem B(ii): (e.B.meas) and (e.B.second)**, with `u⋆` and the constants of paper 1. -/
public theorem partII (h53 : MeasurementLimits.Stmt) (η : Mollifier) :
    ∃ uStar c₀ c₁ C₁ : ℝ, 0 < uStar ∧ uStar ≤ 1 ∧ 0 ≤ C₁ ∧ uStar * (|c₀| + |c₁| + C₁) ≤ 1 ∧
    ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ → ∀ R : ℝ, 0 < R → R ≤ exitRadius θ uStar →
      |limitSpread P (ν1 0) R - 1| ≤ C₁ * runningCoupling θ R ∧
      |limitVariance P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R - runningCoupling θ R| +
        |limitNoise P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R - runningCoupling θ R| ≤
          C₁ * runningCoupling θ R ^ 2 ∧
      |1 / limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R -
          1 / runningCoupling θ R - c₀ - c₁ * runningCoupling θ R| ≤
        C₁ * runningCoupling θ R ^ 2 := by
  obtain ⟨u₁, θ₁, C₁, c₀, c₁, hu₁, hθ₁, hC₁, hSO⟩ := Weak.secondOrder η
  obtain ⟨v₁, _, hv₁, -, hbr⟩ := Weak.weakCoupling_of_runningCoupling η
  obtain ⟨_, -, hIV⟩ := partIV h53 η
  set K := |c₀| + |c₁| + C₁ with hKdef
  have hK0 : 0 ≤ K := by positivity
  set uStar := min (min u₁ v₁ / 2) (min 1 (1 / (1 + K))) with hus
  have hm0 : 0 < min u₁ v₁ := lt_min hu₁ hv₁
  have hpos : 0 < uStar := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hle1 : uStar ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hlt : uStar < min u₁ v₁ := (min_le_left _ _).trans_lt (by linarith)
  have hKs : uStar * K ≤ 1 := by
    have h1 : uStar ≤ 1 / (1 + K) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨uStar, c₀, c₁, C₁, hpos, hle1, hC₁, hKs, ?_⟩
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hTF R hR hRe
  obtain ⟨hu0, huS⟩ := runningCoupling_mem hpos hR hRe
  have hgpos := (hIV θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hR).1
  obtain ⟨m, μ, hμ, N, hN, hV, hQ, hg⟩ := exists_prelimit h53 hφ hTF hR
  have hψ : Tendsto (fun k => φ (k + m)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  have heps : Tendsto (fun k => S.eps (φ (k + m))) atTop (𝓝 0) := S.tendsto_eps.comp hψ
  have hside : Tendsto (fun k => S.side (φ (k + m))) atTop atTop := S.tendsto_side.comp hψ
  have hRb : R < scatteringLength θ := hRe.trans_lt (exitRadius_lt hpos)
  have hu := tendsto_weak_runningCoupling S.toStationarySequence hψ hR hRb
  set uk := fun k => Weak.runningCoupling η (S.v (φ (k + m))) (S.eps (φ (k + m))) R with hukdef
  set u := runningCoupling θ R with hudef
  -- the hypotheses of Proposition 6.16 for large `k`
  have hev : ∀ᶠ k in atTop, 0 < uk k ∧ uk k ≤ min u₁ v₁ ∧ S.eps (φ (k + m)) ≤ R ∧
      R ≤ S.side (φ (k + m)) :=
    (hu.eventually (lt_mem_nhds hu0)).and <|
      (hu.eventually (ge_mem_nhds (huS.trans_lt hlt))).and <|
        (heps.eventually (ge_mem_nhds hR)).and (hside.eventually_ge_atTop R)
  set gk := fun k => Weak.measuredCoupling η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k)
    (N.P k) (N.ξ k) with hgk
  set err := fun k => uk k ^ 2 + (S.eps (φ (k + m)) / R) ^ θ₁ +
    (ENNReal.ofReal (S.side (φ (k + m)) / R)).toReal ^ (-θ₁) with herr
  have hSOk : ∀ᶠ k in atTop,
      |spread (μ k) - 1| ≤ C₁ * uk k ∧
      |Weak.pointVariance η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k) (N.P k) (N.ξ k) -
          uk k| +
        |Weak.measuredNoise η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k) (N.P k) (N.ξ k) -
          uk k| ≤ C₁ * uk k ^ 2 ∧
      |(gk k)⁻¹ - (uk k)⁻¹ - c₀ - c₁ * uk k| ≤ C₁ * err k := by
    filter_upwards [hev] with k ⟨hk0, hk1, hεR, hRL⟩
    obtain ⟨hWC, href, -⟩ := hbr (min u₁ v₁) (S.v (φ (k + m))) (S.eps (φ (k + m))) R
      (min_le_right _ _) (S.v_pos _) (S.eps_pos _) hεR hk0 hk1
    have hWC₁ : WeakCoupling η u₁ (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) :=
      { hWC with coupling_le := hWC.coupling_le.trans (min_le_left _ _) }
    have h1l : 1 ≤ ENNReal.ofReal (S.side (φ (k + m)) / R) :=
      ENNReal.one_le_ofReal.2 ((one_le_div hR).2 hRL)
    have h := hSO (N.Ω k) (N.P k) _ (N.ξ k) (N.white k) h1l ENNReal.ofReal_lt_top _ _ hWC₁
      (μ k) (hμ k)
    simp only [href] at h
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  -- the errors vanish
  have herr0 : Tendsto err atTop (𝓝 (u ^ 2)) := by
    have h1 : Tendsto (fun k => (S.eps (φ (k + m)) / R) ^ θ₁) atTop (𝓝 0) := by
      have hd : Tendsto (fun k => S.eps (φ (k + m)) / R) atTop (𝓝 0) := by
        simpa only [zero_div] using heps.div_const R
      have hc := (Real.continuousAt_rpow_const 0 θ₁ (Or.inr hθ₁.le)).tendsto.comp hd
      rwa [Real.zero_rpow hθ₁.ne'] at hc
    have h2 : Tendsto (fun k => (ENNReal.ofReal (S.side (φ (k + m)) / R)).toReal ^ (-θ₁)) atTop
        (𝓝 0) := by
      have hc := (tendsto_rpow_neg_atTop hθ₁).comp (hside.atTop_div_const hR)
      refine hc.congr' ?_
      filter_upwards [hside.eventually_ge_atTop 0] with k hk
      simp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (div_nonneg hk hR.le)]
    have := ((hu.pow 2).add h1).add h2
    simpa only [add_zero] using this
  refine ⟨?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto ((hN.sub_const 1).abs) (hu.const_mul C₁)
      (hSOk.mono fun k hk => hk.1)
  · exact le_of_tendsto_of_tendsto (((hV.sub hu).abs).add ((hQ.sub hu).abs))
      ((hu.pow 2).const_mul C₁) (hSOk.mono fun k hk => hk.2.1)
  · have hl := le_of_tendsto_of_tendsto
      (((((hg.inv₀ hgpos.ne').sub (hu.inv₀ hu0.ne')).sub_const c₀).sub (hu.const_mul c₁)).abs)
      (herr0.const_mul C₁) (hSOk.mono fun k hk => hk.2.2)
    rw [one_div, one_div]
    exact hl

end KPZ.SHF.TheoremBProof
