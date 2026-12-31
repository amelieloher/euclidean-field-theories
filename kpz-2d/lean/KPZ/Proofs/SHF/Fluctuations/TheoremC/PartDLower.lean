module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartDVar
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartDBound
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartC
import KPZ.Proofs.SHF.Fluctuations.TheoremC.Translate
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.KernelLimit.All

/-!
# Theorem C(d) of the SHF paper: the variance, for a reference limit point

Source: `paper-shf/sections/06-fluctuations.tex:64-72`.

* `fixed_upper`: "In particular `1 + Var[G]^{1/2} ≤ C(b) A_*(T)`", from (e.fixed.mean) at `p = 2`.
* `fixed_lower`: "For the variance from below ... `G ≥ G^*_{s,T-s}(0,0) - 2 log T - C`
  [`gain_ge_center`] ... `z = C(b) + 3`. By (T.inv) and Proposition 2.4(v), if `T'` is at least
  the `T_0` of that proposition, then `G^*_{s,T-s}(0,0) ≥ γ_*T' + zA` with probability at least
  `e^{-C(1+z)²}`. By Proposition 2.4(iii), `2 log T + C ≤ 2A` for `T ≥ T_1(b)`. Then
  `G - E[G] ≥ A` with a probability that is bounded below by a positive constant depending on
  `b`, and `Var[G] ≥ c(b) A² ≥ c(b) A_*(T)²`."
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier}

/-- **`1 + Var[G]^{1/2} ≤ C(b) A_*(T)`.** -/
theorem fixed_upper {δ C : ℝ} {Cpα : ℝ → ℝ → ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hC : 0 < C)
    (hCpα : ∀ p α, 0 < Cpα p α)
    (hsup : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → SupBound P Z Cpα)
    {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) (hg : GrowthBound P Z₀ δ C)
    (hγ : -C ≤ flowFreeEnergy P Z₀ 1) (hγ0 : flowFreeEnergy P Z₀ 1 ≤ 0)
    {b T : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hB : 2 ≤ b * T) :
    1 + Real.sqrt (variance (flowGain Z₀ (b * T) 0 T 0 0) P) ≤
      (1 + kpConst C Cpα b 2) * flowSize P Z₀ 1 T := by
  have hlp := fixed_lp hδ hδ4 hC hCpα hsup hZ₀ hg hγ hγ0 hb hb2 hB one_le_two
  have hA1 := Transfer.one_le_flowSize P Z₀ 1 T
  have hK0 := kpConst_pos hC hCpα hb hb2 2
  have hK : 0 ≤ kpConst C Cpα b 2 * flowSize P Z₀ 1 T := by positivity
  have hv := variance_le_of_eLpNorm_two
    (Transfer.measurable_flowGain hZ₀.1 (b * T) 0 T 0 0).aestronglyMeasurable hK hlp
  have hs : Real.sqrt (variance (flowGain Z₀ (b * T) 0 T 0 0) P) ≤
      kpConst C Cpα b 2 * flowSize P Z₀ 1 T := by
    rw [← Real.sqrt_sq hK]
    exact Real.sqrt_le_sqrt hv
  have : (1 + kpConst C Cpα b 2) * flowSize P Z₀ 1 T =
      flowSize P Z₀ 1 T + kpConst C Cpα b 2 * flowSize P Z₀ 1 T := by ring
  linarith

/-- **`Var[G]^{1/2} ≥ c(b) A_*(T)`.** -/
theorem fixed_lower {δ T₀ C : ℝ} {Cpα : ℝ → ℝ → ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hC : 0 < C)
    (hCpα : ∀ p α, 0 < Cpα p α)
    (hsup : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → SupBound P Z Cpα)
    (hv : ∀ Z : Flow Ω, IsRefLimitPoint η P Z → ∀ T z : ℝ, T₀ ≤ T → 0 ≤ z →
      ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
        P {ω | flowFreeEnergy P Z 1 * T + z * flowSize P Z 1 T ≤ flowGain Z 1 0 T 0 0 ω})
    {Z₀ : Flow Ω} (hZ₀ : IsRefLimitPoint η P Z₀) (hg : GrowthBound P Z₀ δ C)
    {b T : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hB : 2 ≤ b * T) (hT₀ : T₀ ≤ (1 - 2 * b) * T)
    (hlog : 2 * Real.log T + centerConst ≤ 2 * C⁻¹ * ((1 - 2 * b) * T) ^ δ) :
    (lowConst C Cpα b)⁻¹ * flowSize P Z₀ 1 T ≤
      1 + Real.sqrt (variance (flowGain Z₀ (b * T) 0 T 0 0) P) := by
  obtain ⟨hT, hBT, hT'1, hT'2, hT'T, hTK⟩ := fixed_times hb hb2 hB
  set B := b * T
  set T' := T - 2 * (B - 1)
  set γ := flowFreeEnergy P Z₀ 1
  set A' := flowSize P Z₀ 1 T'
  set L := lbConst Cpα b 1
  set z := L + 3
  set e := Real.exp (-C * (1 + z) ^ 2)
  have hA'1 : 1 ≤ A' := Transfer.one_le_flowSize P Z₀ 1 T'
  have hL0 := lbConst_pos hCpα hb hb2 1
  -- the mean
  have hX := Transfer.memLp_two_flowGain kernelLimit_partMoments hZ₀
    (⟨(B, 0, T), by positivity, by linarith⟩ : SmoothingTriple) 0 0
  dsimp only at hX
  have hlp1 := lp_bound hCpα hZ₀ hsup (by linarith) hBT le_rfl
  rw [ENNReal.ofReal_one] at hlp1
  have hc := hCpα (2 * 1) 1
  have hL1 : Cpα (2 * 1) 1 + 4 * B / T' * Cpα (2 * 1) 1 ^ 2 + Real.log 2 ≤ L := by
    simp only [L, lbConst]
    have h4 : 4 * B / T' ≤ 4 * b / (1 - 2 * b) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      simp only [B]
      nlinarith
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (Cpα (2 * 1) 1))
    linarith
  have hL0' : 0 ≤ (Cpα (2 * 1) 1 + 4 * B / T' * Cpα (2 * 1) 1 ^ 2 + Real.log 2) * A' := by
    have := Real.log_nonneg one_le_two
    have : 0 ≤ 4 * B / T' := by apply div_nonneg <;> linarith
    positivity
  have hmean := integral_le_of_eLpNorm_one (hX.integrable one_le_two) hL0' hlp1
  have hmean' : ∫ ω, flowGain Z₀ B 0 T 0 0 ω ∂P ≤ γ * T' + L * A' := by
    have := mul_le_mul_of_nonneg_right hL1 (by linarith : (0 : ℝ) ≤ A')
    linarith
  -- `2 log T + C₀ ≤ 2A`
  have hlogA : 2 * Real.log T + centerConst ≤ 2 * A' := by
    have h1 := (hg 1 T' le_rfl (by linarith)).1
    rw [div_one, Transfer.flowSize_of_le_two P Z₀ (by norm_num : (1 : ℝ) ≤ 2), div_one] at h1
    have h2 : ((1 - 2 * b) * T) ^ δ ≤ T' ^ δ :=
      Real.rpow_le_rpow (by nlinarith) hT'1 hδ.le
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hC.le)
    linarith
  -- the event of Proposition 2.4(v) for the translated limit point
  have hE : ENNReal.ofReal e ≤
      P {ω | γ * T' + z * A' ≤ flowGain Z₀ 1 (B - 1) (T - (B - 1)) 0 0 ω} := by
    have h := hv _ (isRefLimitPoint_translate hZ₀ (B - 1)) T' z (hT₀.trans hT'1) (by positivity)
    rw [(flowFreeEnergy_translate hZ₀ (B - 1) (hsup Z₀ hZ₀).1).2, flowSize_translate hZ₀,
      flowGain_translate] at h
    have hs : B - 1 + T' = T - (B - 1) := by simp only [T']; ring
    rwa [hs] at h
  have hpart1 := kernelLimit_partFunctions.1 η Ω P Z₀ hZ₀
    ⟨(1, B - 1, T - (B - 1)), one_pos, by linarith⟩
  have hpart2 := kernelLimit_partFunctions.1 η Ω P Z₀ hZ₀
    (⟨(B, 0, T), by positivity, by linarith⟩ : SmoothingTriple)
  dsimp only at hpart1 hpart2
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | γ * T' + z * A' ≤ flowGain Z₀ 1 (B - 1) (T - (B - 1)) 0 0 ω} →
      ∫ ω', flowGain Z₀ B 0 T 0 0 ω' ∂P + A' ≤ flowGain Z₀ B 0 T 0 0 ω := by
    filter_upwards [hpart1, hpart2] with ω h1 h2 hω
    have hcen := gain_ge_center hZ₀.1 (by linarith) hBT h1.1 (h2.1 0 0).2 h1.2
    have hω' : γ * T' + z * A' ≤ flowGain Z₀ 1 (B - 1) (T - (B - 1)) 0 0 ω := hω
    have hz : z * A' = L * A' + 3 * A' := by simp only [z]; ring
    linarith
  have hvar := mul_sq_le_variance hX (by linarith : (0 : ℝ) < A') hE hae
  have he : 0 < e := Real.exp_pos _
  have hsq : Real.sqrt e * A' ≤ Real.sqrt (variance (flowGain Z₀ B 0 T 0 0) P) := by
    calc Real.sqrt e * A' = Real.sqrt (e * A' ^ 2) := by
          rw [Real.sqrt_mul he.le, Real.sqrt_sq (by linarith)]
      _ ≤ _ := Real.sqrt_le_sqrt hvar
  have hcmp := (size_compare hg hC hδ hδ4 (by linarith) hT'T hTK).2
  have h12 : 0 < 1 - 2 * b := by linarith
  have hlow : (lowConst C Cpα b)⁻¹ * (C * (1 - 2 * b)⁻¹ * A') = Real.sqrt e * A' := by
    have hse : 0 < Real.sqrt e := Real.sqrt_pos.2 he
    simp only [lowConst, e, z, L]
    field_simp
  have hlc := lowConst_pos hC Cpα hb2
  calc (lowConst C Cpα b)⁻¹ * flowSize P Z₀ 1 T
      ≤ (lowConst C Cpα b)⁻¹ * (C * (1 - 2 * b)⁻¹ * A') := by gcongr
    _ = Real.sqrt e * A' := hlow
    _ ≤ _ := hsq
    _ ≤ _ := by linarith [Real.sqrt_nonneg (variance (flowGain Z₀ B 0 T 0 0) P)]

end KPZ.SHF.TheoremCProof
