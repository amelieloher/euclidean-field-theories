module

public import KPZ.Statements.SHF.Coupling
public import KPZ.Proofs.SHF.TheoremB.Flow
import KPZ.Proofs.SHF.TheoremB.Prelimit
import KPZ.Proofs.SHF.TheoremB.Size
import KPZ.Proofs.SHF.TheoremB.PartIV
import KPZ.Proofs.Strong.TheoremB
import KPZ.Proofs.Strong.Measurements.RadiiOfOrderOne

/-!
# Theorem B(iii) of the SHF paper: strong coupling

Source: `paper-shf/sections/05-coupling.tex:119-123`.
* `R ≥ R_*(θ)` (`partIII_large`): in units of `R_*(θ)`, paper 2's Theorem B (`KPZ.Strong.theoremB`,
  `V = 1`) bounds the four ratios for large `k`; its condition `L_k ≥ C 𝓇_{v_k}(R²)` holds for large
  `k` because the sizes converge (`exists_size_tendsto`, Proposition 2.4(i)), and the ratios pass
  to the limit with `A_{v_k} → A_θ`.
* `R_e ≤ R ≤ R_*(θ)` (`partIII_small`): `A_θ(R²) = 1`; in units of `R`, the pair
  `(ε_k/R, v_k)` satisfies (e.window) with a constant depending only on `ρ` and `u⋆`, and paper 2's
  Lemma 7.11 (`KPZ.Strong.radiiOfOrderOne`) at the radius one gives `1 ≤ 𝒩^{(k)}_R ≤ C`,
  `c ≤ 𝒱^{(k)}_R, 𝒬^{(k)}_R ≤ C`; the limits obey the same bounds, and `g_R = 𝒬_R/𝒩_R³`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.TheoremBProof

/-- `A_θ ≥ 1`. -/
theorem one_le_flowSize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) :
    1 ≤ flowSize P Z b T := by
  unfold flowSize
  split_ifs
  · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · exact le_rfl

/-- **Theorem B(iii) for `R ≥ R_*(θ)`.** -/
theorem partIII_large (h53 : MeasurementLimits.Stmt) (η : Mollifier) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ),
    StrictMono φ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ → ∀ R : ℝ, unitLength η θ ≤ R →
      let A := flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2)
      limitSpread P (ν1 0) R / A ∈ Set.Icc C⁻¹ C ∧
      limitVariance P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
      limitNoise P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
      limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R ∈ Set.Icc C⁻¹ C := by
  obtain ⟨CB, hCB1, hB⟩ := Strong.TheoremB.proof η 1 one_pos
  refine ⟨CB, hCB1, ?_⟩
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hTF R hRU
  have hU : 0 < unitLength η θ := Real.exp_pos _
  have hR : 0 < R := hU.trans_le hRU
  obtain ⟨m, μ, hμ, N, hN, hV, hQ, hg⟩ := exists_prelimit h53 hφ hTF hR
  obtain ⟨N', hsize⟩ := exists_size_tendsto hφ hTF
  set R' := R / unitLength η θ with hR'
  have hR'1 : 1 ≤ R' := by rw [hR', le_div_iff₀ hU, one_mul]; exact hRU
  have hψ : Tendsto (fun k => φ (k + m)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  have hv : Tendsto (fun k => S.v (φ (k + m))) atTop (𝓝 0) :=
    (tendsto_v S.toStationarySequence).comp hψ
  have hside : Tendsto (fun k => S.side (φ (k + m))) atTop atTop := S.tendsto_side.comp hψ
  have hA := (hsize (R' ^ 2)).comp (tendsto_add_atTop_nat m)
  have hAeq : unitLength η θ ^ 2 * R' ^ 2 = R ^ 2 := by rw [hR']; field_simp
  rw [hAeq] at hA
  set A := flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2) with hAdef
  have hA1 : 1 ≤ A := one_le_flowSize _ _ _ _
  set Ak := fun k => Strong.size η (S.v (φ (k + m))) (N'.P (k + m)) (N'.ξ (k + m)) (R' ^ 2)
    with hAk
  set K := CB * Real.sqrt (R' ^ 2 * (A + 1)) * unitLength η θ
  have hev : ∀ᶠ k in atTop, S.v (φ (k + m)) ≤ 1 ∧ K ≤ S.side (φ (k + m)) ∧ Ak k ≤ A + 1 :=
    (hv.eventually (ge_mem_nhds one_pos)).and <| (hside.eventually_ge_atTop _).and <|
      hA.eventually (ge_mem_nhds (lt_add_one _))
  have hk : ∀ᶠ k in atTop,
      spread (μ k) / Ak k ∈ Set.Icc CB⁻¹ CB ∧
      Weak.pointVariance η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k) (N.P k) (N.ξ k) /
        Ak k ^ 2 ∈ Set.Icc CB⁻¹ CB ∧
      Weak.measuredNoise η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k) (N.P k) (N.ξ k) /
        Ak k ^ 3 ∈ Set.Icc CB⁻¹ CB ∧
      Weak.measuredCoupling η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k) (N.P k) (N.ξ k) ∈
        Set.Icc CB⁻¹ CB := by
    filter_upwards [hev] with k ⟨hv1, hKL, hAk1⟩
    have hd : Strong.starCutoff (S.v (φ (k + m))) / R' = S.eps (φ (k + m)) / R := by
      rw [eps_eq S.toStationarySequence, hR']
      change refCutoff (S.v (φ (k + m))) / (R / unitLength η θ) = _
      field_simp
    have hl : ENNReal.ofReal (S.side (φ (k + m)) / R) =
        ENNReal.ofReal (S.side (φ (k + m)) / unitLength η θ / R') := by
      rw [hR']; congr 1; field_simp
    have hLk : CB * Real.sqrt (R' ^ 2 * Ak k) ≤ S.side (φ (k + m)) / unitLength η θ := by
      rw [le_div_iff₀ hU]
      refine le_trans ?_ hKL
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left hAk1 (sq_nonneg _))) (by positivity)) hU.le
    have h := hB (N'.Ω (k + m)) (N'.P (k + m)) (N'.ξ (k + m)) (N'.white (k + m)).toIsWhiteNoise
      _ (N.Ω k) (N.P k) (N.ξ k) (N.white k) (S.v (φ (k + m))) R'
      (S.side (φ (k + m)) / unitLength η θ) (S.v_pos _) hv1 hR'1 hl hLk (μ k) (hd ▸ hμ k)
    rw [hd] at h
    exact h
  have hAk0 : Tendsto Ak atTop (𝓝 A) := hA
  have hA0 : A ≠ 0 := (one_pos.trans_le hA1).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isClosed_Icc.mem_of_tendsto (hN.div hAk0 hA0) (hk.mono fun k hk => hk.1)
  · exact isClosed_Icc.mem_of_tendsto (hV.div (hAk0.pow 2) (pow_ne_zero 2 hA0))
      (hk.mono fun k hk => hk.2.1)
  · exact isClosed_Icc.mem_of_tendsto (hQ.div (hAk0.pow 3) (pow_ne_zero 3 hA0))
      (hk.mono fun k hk => hk.2.2.1)
  · exact isClosed_Icc.mem_of_tendsto hg (hk.mono fun k hk => hk.2.2.2)

/-- `R_e = r_e R_*(θ)` with `r_e = e^{I_ρ} e^{-2π/u⋆}`, which does not depend on `θ`. -/
theorem exitRadius_eq (η : Mollifier) (θ uStar : ℝ) :
    exitRadius θ uStar =
      Real.exp (interactionLog η) * Real.exp (-(2 * Real.pi / uStar)) * unitLength η θ := by
  rw [exitRadius_def, scatteringLength_eq]; ring

/-- **Theorem B(iii) for `R_e ≤ R ≤ R_*(θ)`.** -/
theorem partIII_small (h53 : MeasurementLimits.Stmt) (η : Mollifier) (uStar : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ),
    StrictMono φ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ → ∀ R : ℝ, exitRadius θ uStar ≤ R →
      R ≤ unitLength η θ →
      let A := flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2)
      limitSpread P (ν1 0) R / A ∈ Set.Icc C⁻¹ C ∧
      limitVariance P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
      limitNoise P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
      limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R ∈ Set.Icc C⁻¹ C := by
  set re := Real.exp (interactionLog η) * Real.exp (-(2 * Real.pi / uStar)) with hre
  have hre0 : 0 < re := by positivity
  set V' := max 1 ((2 * Real.pi)⁻¹ * |Real.log re|) with hV'
  obtain ⟨C7, c7, hC7, hc7, h711⟩ := Strong.radiiOfOrderOne η V' 1 (le_max_left _ _) le_rfl
  set C := max C7 (max (1 / c7) (C7 ^ 3 / c7)) with hCdef
  have hC1 : 1 ≤ C := hC7.trans (le_max_left _ _)
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hCc : C⁻¹ ≤ c7 := by
    have h : 1 / c7 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hc7] at h
    rw [inv_le_iff_one_le_mul₀ hC0]; linarith
  have hCg : C⁻¹ ≤ c7 / C7 ^ 3 := by
    have h : C7 ^ 3 / c7 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have h3 : 0 < C7 ^ 3 := by positivity
    rw [div_le_iff₀ hc7] at h
    rw [inv_le_iff_one_le_mul₀ hC0, div_mul_eq_mul_div, le_div_iff₀ h3]; linarith
  refine ⟨C, hC1, ?_⟩
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hTF R hRe hRU
  have hU : 0 < unitLength η θ := Real.exp_pos _
  have hRe' : exitRadius θ uStar = re * unitLength η θ := exitRadius_eq η θ uStar
  have hR : 0 < R := lt_of_lt_of_le (by rw [hRe']; positivity) hRe
  -- `A_θ(R²) = 1`
  have hA : flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2) = 1 := by
    unfold flowSize
    have : ¬ 2 * unitLength η θ ^ 2 < R ^ 2 := by nlinarith
    simp only [this, ite_false]
  obtain ⟨m, μ, hμ, N, hN, hV, hQ, -⟩ := exists_prelimit h53 hφ hTF hR
  have hψ : Tendsto (fun k => φ (k + m)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  have hv : Tendsto (fun k => S.v (φ (k + m))) atTop (𝓝 0) :=
    (tendsto_v S.toStationarySequence).comp hψ
  have heps : Tendsto (fun k => S.eps (φ (k + m))) atTop (𝓝 0) := S.tendsto_eps.comp hψ
  have hside : Tendsto (fun k => S.side (φ (k + m))) atTop atTop := S.tendsto_side.comp hψ
  -- the window constant in units of `R`
  have hwin_abs : |(2 * Real.pi)⁻¹ * Real.log (unitLength η θ / R)| ≤ V' := by
    have h1 : 1 ≤ unitLength η θ / R := by rw [le_div_iff₀ hR, one_mul]; exact hRU
    have h2 : unitLength η θ / R ≤ 1 / re := by
      rw [div_le_div_iff₀ hR hre0, one_mul]; rw [hRe'] at hRe; linarith
    have hl0 : 0 ≤ Real.log (unitLength η θ / R) := Real.log_nonneg h1
    have hl1 : Real.log (unitLength η θ / R) ≤ |Real.log re| := by
      calc Real.log (unitLength η θ / R) ≤ Real.log (1 / re) :=
            Real.log_le_log (by positivity) h2
        _ = -Real.log re := by rw [one_div, Real.log_inv]
        _ ≤ |Real.log re| := neg_le_abs _
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hl1 (by positivity)).trans (le_max_right _ _)
  have hev : ∀ᶠ k in atTop, S.eps (φ (k + m)) ≤ R ∧ S.v (φ (k + m)) ≤ 1 ∧
      C7 * R ≤ S.side (φ (k + m)) :=
    (heps.eventually (ge_mem_nhds hR)).and <| (hv.eventually (ge_mem_nhds one_pos)).and <|
      hside.eventually_ge_atTop _
  have hk : ∀ᶠ k in atTop,
      spread (μ k) ∈ Set.Icc 1 C7 ∧
      Weak.pointVariance η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k) (N.P k) (N.ξ k) ∈
        Set.Icc c7 C7 ∧
      Weak.measuredNoise η (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) (μ k) (N.P k) (N.ξ k) ∈
        Set.Icc c7 C7 := by
    filter_upwards [hev] with k ⟨hεR, hv1, hL⟩
    have hε := S.eps_pos (φ (k + m))
    have hwin : TwoSidedWindow V' (S.eps (φ (k + m)) / R) (S.v (φ (k + m))) :=
      { d_pos := div_pos hε hR
        d_le_one := (div_le_one hR).2 hεR
        v_pos := S.v_pos _
        v_le := hv1.trans (le_max_left _ _)
        abs_sub_le := by
          rw [one_div_div, window_eq S.toStationarySequence _ hR]; exact hwin_abs }
    have hl : ENNReal.ofReal (S.side (φ (k + m)) / R) =
        ENNReal.ofReal (S.side (φ (k + m)) / R / 1) := by rw [div_one]
    have hL' : C7 ≤ S.side (φ (k + m)) / R := by rw [le_div_iff₀ hR]; exact hL
    have hμ' : IsStationaryLaw η (S.eps (φ (k + m)) / R / 1) (S.v (φ (k + m)))
        (ENNReal.ofReal (S.side (φ (k + m)) / R)) (μ k) := by rw [div_one]; exact hμ k
    have h := h711 _ (N.Ω k) (N.P k) (N.ξ k) (N.white k) _ _ hwin 1 _ le_rfl
      (by rw [Real.sqrt_one]) hl hL' (μ k) hμ'
    simp only [div_one] at h
    exact h
  have hNl := isClosed_Icc.mem_of_tendsto hN (hk.mono fun k hk => hk.1)
  have hVl := isClosed_Icc.mem_of_tendsto hV (hk.mono fun k hk => hk.2.1)
  have hQl := isClosed_Icc.mem_of_tendsto hQ (hk.mono fun k hk => hk.2.2)
  intro A
  have hA' : A = 1 := hA
  simp only [hA', div_one, one_pow]
  set Nl := limitSpread P (ν1 0) R
  set Ql := limitNoise P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R
  have hN1 : 1 ≤ Nl := hNl.1
  have hN3 : 1 ≤ Nl ^ 3 := one_le_pow₀ hN1
  have hN3' : Nl ^ 3 ≤ C7 ^ 3 := pow_le_pow_left₀ (by linarith) hNl.2 3
  have hCC7 : C7 ≤ C := le_max_left _ _
  refine ⟨⟨(inv_le_one_of_one_le₀ hC1).trans hN1, hNl.2.trans hCC7⟩,
    ⟨hCc.trans hVl.1, hVl.2.trans hCC7⟩, ⟨hCc.trans hQl.1, hQl.2.trans hCC7⟩, ?_, ?_⟩
  · -- `g_R = 𝒬_R/𝒩_R³ ≥ c/C³`
    change C⁻¹ ≤ Ql / Nl ^ 3
    refine hCg.trans ?_
    exact div_le_div₀ (by linarith [hQl.1]) hQl.1 (by positivity) hN3'
  · change Ql / Nl ^ 3 ≤ C
    refine le_trans ?_ (hQl.2.trans hCC7)
    exact div_le_self (by linarith [hQl.1]) hN3

/-- **Theorem B(iii)** for every `R ≥ R_e`. -/
public theorem partIII (h53 : MeasurementLimits.Stmt) (η : Mollifier) (uStar : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : ℝ) (S : TwoFutureSequence η (unitLength η θ)) (φ : ℕ → ℕ),
    StrictMono φ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
    TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ → ∀ R : ℝ, exitRadius θ uStar ≤ R →
      let A := flowSize P Z1 (unitLength η θ ^ 2) (R ^ 2)
      limitSpread P (ν1 0) R / A ∈ Set.Icc C⁻¹ C ∧
      limitVariance P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R / A ^ 2 ∈ Set.Icc C⁻¹ C ∧
      limitNoise P (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R / A ^ 3 ∈ Set.Icc C⁻¹ C ∧
      limitCoupling P (ν1 0) (ν1 (R ^ 2).toNNReal) (ν2 (R ^ 2).toNNReal) R ∈ Set.Icc C⁻¹ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := partIII_large h53 η
  obtain ⟨C₂, hC₂, h₂⟩ := partIII_small h53 η uStar
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro θ S φ hφ Ω _ P _ ν1 ν2 Z1 Z2 Ψ hTF R hRe
  have hwid : ∀ {C' x : ℝ}, 1 ≤ C' → C' ≤ max C₁ C₂ → x ∈ Set.Icc C'⁻¹ C' →
      x ∈ Set.Icc (max C₁ C₂)⁻¹ (max C₁ C₂) := fun {C' x} hC' hle hx =>
    ⟨(inv_anti₀ (one_pos.trans_le hC') hle).trans hx.1, hx.2.trans hle⟩
  by_cases hRU : R ≤ unitLength η θ
  · obtain ⟨a, b, c, d⟩ := h₂ θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R hRe hRU
    exact ⟨hwid hC₂ (le_max_right _ _) a, hwid hC₂ (le_max_right _ _) b,
      hwid hC₂ (le_max_right _ _) c, hwid hC₂ (le_max_right _ _) d⟩
  · obtain ⟨a, b, c, d⟩ := h₁ θ S φ hφ Ω P ν1 ν2 Z1 Z2 Ψ hTF R (le_of_not_ge hRU)
    exact ⟨hwid hC₁ (le_max_left _ _) a, hwid hC₁ (le_max_left _ _) b,
      hwid hC₁ (le_max_left _ _) c, hwid hC₁ (le_max_left _ _) d⟩

end KPZ.SHF.TheoremBProof
