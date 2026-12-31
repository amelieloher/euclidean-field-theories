module

public import KPZ.Statements.SHF.JunctionTested
import KPZ.Proofs.SHF.Junction
import KPZ.Proofs.SHF.Junction.Reveal
import KPZ.Proofs.SHF.Junction.Profile
import KPZ.Proofs.SHF.Junction.Frozen
import KPZ.Proofs.SHF.Junction.TestedCore
import KPZ.Proofs.SHF.Junction.TestedIdent
import KPZ.Proofs.SHF.Junction.TestedMass
import KPZ.Proofs.SHF.Junction.PairCaseOne
import KPZ.Proofs.Sec08.RemovalRatio.FrozenMoments
import KPZ.Proofs.Sec08.RemovalRatio.Conditional
import KPZ.Proofs.Sec08.RemovalRatio.PairTest
import KPZ.Proofs.Sec08.RemovalRatio.PairDoubling
import KPZ.Proofs.Common.BridgeSampling
import KPZ.Proofs.Foundations.Measurability.Mass

/-!
# Proposition 3.4 of the SHF paper (`p.tested`)

Proof of `KPZ.SHF.Tested.Stmt` (`paper-shf/sections/03-junction.tex`, Proposition 3.4). Given
`F_{J₀}`, `𝐌^I(Φ) - 𝐌^{I∖J₀}(Φ) = e^{G^{I∖J₀}} (K(Φ W) - K(Φ))` with the frozen law
`K = 𝐏^{I∖J₀}` and the fresh weight `W` (`junction_tested_ident`); the conditional bound is
`junction_tested_conditional` with the frozen pair bound `junction_frozen_pair`. For the laws,
`𝐏^I(Φ) - 𝐏^{I∖J₀}(Φ) = (K(Φ W) - K(Φ) - (Ξ - 1) K(Φ))/Ξ`, and the Cauchy–Schwarz inequality
with Theorem 3.1 (`E[Λ_J | F_J]`, `E[Ξ^{-2} | F_J]`, (e.junction)) gives (e.tested.normalised).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

private theorem tested_real {q y k M : ℝ} (hq : 0 < q) (hk : |k| ≤ M) :
    |q⁻¹ * y - k| ≤ |y - k| * q⁻¹ + M * (|q - 1| * q⁻¹) := by
  have e : q⁻¹ * y - k = (y - k) * q⁻¹ - k * ((q - 1) * q⁻¹) := by field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hq)]
  gcongr

private theorem tested_sq_mass {m : ℝ≥0∞} (hm : m ≠ ⊤) (D : ℝ) :
    ENNReal.ofReal ((m.toReal * D) ^ 2) = m ^ 2 * ENNReal.ofReal (D ^ 2) := by
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hm]

private theorem tested_inv_sq {x : ℝ≥0∞} (h0 : x ≠ 0) (ht : x ≠ ⊤) :
    ENNReal.ofReal (x.toReal⁻¹) ^ 2 = x ^ (-2 : ℝ) := by
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht,
    ENNReal.rpow_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ENNReal.inv_pow]

/-- **Proposition 3.4 (`p.tested`)** of the SHF paper. -/
public theorem junction_tested : Tested.Stmt := by
  intro η V' hV
  obtain ⟨Kp, hKp, hpair⟩ := junction_frozen_pair η V' hV
  obtain ⟨C₁, hC₁, hprof⟩ := junction_partProfile η V' hV 1 one_pos
  obtain ⟨C₂, hC₂, hinv⟩ := junction_partInverse η V' hV 2 two_pos
  obtain ⟨C₃, hC₃, hco⟩ := junction_partCoarse η V' hV
  refine ⟨4 * Kp + (Real.sqrt (4 * Kp * C₁) * Real.sqrt C₂ + Real.sqrt C₃ * Real.sqrt C₂),
    by positivity, ?_⟩
  intro d v hw l hl hdl Ω mΩ P _ ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗 hνH hExt hInd
    hmass Φ M hΦ hΦM
  obtain ⟨hH', hCf, hInd', K, hMark, hKm, W, hW, hWfix, hKlaw, hratio, hlawI, htrim, hpos⟩ :=
    junction_reveal hξ η hw.d_pos hw.v_pos hdl hst hI ν hsa hab hbt 𝓗 hνH hExt hInd hmass
  have := hMark
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hl0 : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl
  have hh : 0 < (b - a) / 4 := by linarith
  have hh1 : (b - a) / 4 ≤ 1 := by linarith
  have hlog : 1 / ((b - a) / 4) = 4 / (b - a) := one_div_div _ _
  have hL : 0 < 1 + Real.log (4 / (b - a)) := by
    have : 0 ≤ Real.log (4 / (b - a)) := Real.log_nonneg ((one_le_div (by linarith)).2 hD4)
    linarith
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hΦM (Classical.arbitrary Ω) (Classical.arbitrary Path))
  have hA := (hI.inter (measurableSet_Icc : MeasurableSet (middleHalf a b))).inter
    (measurableSet_Icc (a := s) (b := t))
  have hAf : volume ((I ∩ middleHalf a b) ∩ Set.Icc s t) < ⊤ :=
    ((Metric.isBounded_Icc s t).subset Set.inter_subset_right).measure_lt_top
  have hend : a + (b - a) / 4 + 2 * ((b - a) / 4) = b - (b - a) / 4 := by ring
  have hAs : (I ∩ middleHalf a b) ∩ Set.Icc s t ⊆
      Set.Icc (a + (b - a) / 4) (a + (b - a) / 4 + 2 * ((b - a) / 4)) := by
    rw [hend]
    exact Set.inter_subset_left.trans Set.inter_subset_right
  have hWm := ratio_regional_measurable hCf hW
  have hmean := ratio_freshMean hξ.toIsWhiteNoise η hd hv.le hdl hA hAf hWfix
  have hwP := ratio_pairPotential_bounds η hd hv.le hl0 hdl
  have hF1 : ∀ p : Path × Path, 1 ≤ ∫⁻ ω, W (p.1, ω) * W (p.2, ω) ∂P := by
    intro p
    have hp := ratio_freshPair hξ.toIsWhiteNoise η hd hv.le hdl hA hAf hWfix p 1
    simp only [mul_one] at hp
    rw [hp, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    exact setIntegral_nonneg hA fun u _ => (hwP.2 _).1
  set c := ENNReal.ofReal (Kp / (1 + Real.log (1 / ((b - a) / 4)))) with hc
  have hZ : ∀ᵐ ω ∂P, ∫⁻ p, (∫⁻ ω', W (p.1, ω') * W (p.2, ω') ∂P) ∂((K ω).prod (K ω)) ≤
      1 + c * ∫⁻ p, pathProfilePair d l ((b - a) / 4) (a + (b - a) / 4)
        (a + (b - a) / 4 + 2 * ((b - a) / 4)) p ∂((K ω).prod (K ω)) := by
    filter_upwards [htrim] with ω hω
    exact (hpair hw hl hdl hh hh1 (K ω) hω hξ.toIsWhiteNoise hA hAf hAs hWm hWfix).2
  have hΛ : ∀ᵐ ω ∂P, junctionProfile η d v ξ I s t ν a b ω =
      ∫⁻ p, pathProfilePair d l ((b - a) / 4) (a + (b - a) / 4)
        (a + (b - a) / 4 + 2 * ((b - a) / 4)) p ∂((K ω).prod (K ω)) := by
    filter_upwards [hKlaw] with ω hω
    rw [hω]
    simp only [junctionProfile, pathProfilePair, profilePair, hend]
  have hc4 (x : ℝ≥0∞) : 4 * ENNReal.ofReal (M ^ 2) * (c * x) =
      ENNReal.ofReal (4 * Kp * M ^ 2 / (1 + Real.log (4 / (b - a)))) * x := by
    rw [hc, hlog, ← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  -- the identification of the tested measures, for almost every sample point
  have hΦω (ω : Ω) : Measurable (Φ ω) := hΦ.comp (measurable_const.prodMk measurable_id)
  have hid : ∀ᵐ ω ∂P,
      ∫ X, Φ ω X ∂pathMeasure η d v ξ (I \ middleHalf a b) s t ν ω =
        (mass η d v ξ (I \ middleHalf a b) s t ν ω).toReal *
          ((∫⁻ X, ENNReal.ofReal (Φ ω X) ∂K ω).toReal -
            (∫⁻ X, ENNReal.ofReal (-Φ ω X) ∂K ω).toReal) ∧
      ∫ X, Φ ω X ∂pathMeasure η d v ξ I s t ν ω =
        (mass η d v ξ (I \ middleHalf a b) s t ν ω).toReal *
          ((∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω).toReal -
            (∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω).toReal) ∧
      ∫ X, Φ ω X ∂pathLaw η d v ξ I s t ν ω =
        ((∫⁻ X, W (X, ω) ∂K ω).toReal)⁻¹ *
          ((∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω).toReal -
            (∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω).toReal) := by
    filter_upwards [hKlaw, hlawI, hratio, hpos] with ω hK hlaw hr hp
    exact junction_tested_ident (W := fun X => W (X, ω))
      (hWm.comp (measurable_id.prodMk measurable_const)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hK hlaw hr
      (hΦω ω) (hΦM ω)
  refine ⟨fun B hB => ?_, fun B hB => ?_⟩
  · -- (e.tested)
    obtain ⟨M', hM'm, hM'eq⟩ := junction_mass_version hξ η hd hv.le hdl hst hI
      (R := middleHalf a b) measurableSet_Icc ν
      (H := 𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ))
      (hνH.mono le_sup_left le_rfl) le_sup_right
    have h := junction_tested_conditional hH' hCf hInd' K hKm hW hmean hF1 hZ hΦ hΦM
      (R := fun ω => M' ω ^ 2) (hM'm.pow_const 2) hB
    calc _ = ∫⁻ ω in B, M' ω ^ 2 * ENNReal.ofReal
            ((((∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω).toReal -
              (∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω).toReal) -
              ((∫⁻ X, ENNReal.ofReal (Φ ω X) ∂K ω).toReal -
                (∫⁻ X, ENNReal.ofReal (-Φ ω X) ∂K ω).toReal)) ^ 2) ∂P := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hid, hM'eq, hpos] with ω hi hm hp
          rw [hi.1, hi.2.1, hm, ← mul_sub, tested_sq_mass hp.2.2.2]
      _ ≤ _ := h
      _ = ∫⁻ ω in B, ENNReal.ofReal (4 * Kp * M ^ 2 / (1 + Real.log (4 / (b - a)))) *
            (junctionProfile η d v ξ I s t ν a b ω *
              mass η d v ξ (I \ middleHalf a b) s t ν ω ^ 2) ∂P := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hΛ, hM'eq] with ω hΛω hm
          rw [hc4, hΛω, hm]
          ring
      _ = ENNReal.ofReal (4 * Kp * M ^ 2 / (1 + Real.log (4 / (b - a)))) *
            ∫⁻ ω in B, junctionProfile η d v ξ I s t ν a b ω *
              mass η d v ξ (I \ middleHalf a b) s t ν ω ^ 2 ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          refine div_le_div_of_nonneg_right ?_ hL.le
          have : 0 ≤ Real.sqrt (4 * Kp * C₁) * Real.sqrt C₂ + Real.sqrt C₃ * Real.sqrt C₂ :=
            by positivity
          nlinarith [sq_nonneg M]
  · -- (e.tested.normalised)
    have hBH : MeasurableSet[𝓗.1 ⊔ noiseSigma ξ ((middleHalf a b)ᶜ ×ˢ Set.univ)] B :=
      le_sup_left (a := 𝓗.1) B hB
    have hBm : MeasurableSet B := 𝓗.2 B hB
    set L := 1 + Real.log (4 / (b - a)) with hLdef
    set pB := (P B).toReal with hpB
    have hPB : P B = ENNReal.ofReal pB := (ENNReal.ofReal_toReal (measure_ne_top P B)).symm
    have hpB0 : 0 ≤ pB := ENNReal.toReal_nonneg
    have hS : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    -- measurability in the sample point
    have hΦj : Measurable (fun p : Ω × Path => Φ p.1 p.2) :=
      hΦ.mono (KPZ.prod_mono_left hH') le_rfl
    have hWs : Measurable (fun p : Ω × Path => W (p.2, p.1)) := hWm.comp measurable_swap
    have hY1 : Measurable (fun ω => ∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω) :=
      Measurable.lintegral_kernel_prod_right' (κ := K)
        (f := fun p : Ω × Path => ENNReal.ofReal (Φ p.1 p.2) * W (p.2, p.1))
        (hΦj.ennreal_ofReal.mul hWs)
    have hY2 : Measurable (fun ω => ∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω) :=
      Measurable.lintegral_kernel_prod_right' (κ := K)
        (f := fun p : Ω × Path => ENNReal.ofReal (-Φ p.1 p.2) * W (p.2, p.1))
        (hΦj.neg.ennreal_ofReal.mul hWs)
    have hm1 : Measurable (fun ω => ∫⁻ X, ENNReal.ofReal (Φ ω X) ∂K ω) :=
      Measurable.lintegral_kernel_prod_right' (κ := K)
        (f := fun p : Ω × Path => ENNReal.ofReal (Φ p.1 p.2)) hΦj.ennreal_ofReal
    have hm2 : Measurable (fun ω => ∫⁻ X, ENNReal.ofReal (-Φ ω X) ∂K ω) :=
      Measurable.lintegral_kernel_prod_right' (κ := K)
        (f := fun p : Ω × Path => ENNReal.ofReal (-Φ p.1 p.2)) hΦj.neg.ennreal_ofReal
    have hQm : Measurable (fun ω => ∫⁻ X, W (X, ω) ∂K ω) :=
      Measurable.lintegral_kernel_prod_right' (κ := K) (f := fun p : Ω × Path => W (p.2, p.1)) hWs
    set Dev : Ω → ℝ := fun ω =>
      ((∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω).toReal -
        (∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω).toReal) -
      ((∫⁻ X, ENNReal.ofReal (Φ ω X) ∂K ω).toReal -
        (∫⁻ X, ENNReal.ofReal (-Φ ω X) ∂K ω).toReal) with hDev
    set q : Ω → ℝ := fun ω => (∫⁻ X, W (X, ω) ∂K ω).toReal with hq
    have hDm : Measurable Dev :=
      ((ENNReal.measurable_toReal.comp hY1).sub (ENNReal.measurable_toReal.comp hY2)).sub
        ((ENNReal.measurable_toReal.comp hm1).sub (ENNReal.measurable_toReal.comp hm2))
    have hqm : Measurable q := ENNReal.measurable_toReal.comp hQm
    have hFm : Measurable (fun ω => ENNReal.ofReal |Dev ω|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hDm)
    have hGm : Measurable (fun ω => ENNReal.ofReal (q ω)⁻¹) :=
      ENNReal.measurable_ofReal.comp hqm.inv
    have hHm : Measurable (fun ω => ENNReal.ofReal |q ω - 1|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hqm.sub_const 1))
    -- the pointwise bound
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal |(∫ X, Φ ω X ∂pathLaw η d v ξ I s t ν ω) -
        ∫ X, Φ ω X ∂pathLaw η d v ξ (I \ middleHalf a b) s t ν ω| ≤
        ENNReal.ofReal |Dev ω| * ENNReal.ofReal (q ω)⁻¹ +
          ENNReal.ofReal M * (ENNReal.ofReal |q ω - 1| * ENNReal.ofReal (q ω)⁻¹) := by
      filter_upwards [hid, hKlaw, hratio, hpos] with ω hi hK hr hp
      have hq0 : 0 < q ω := by
        show 0 < (∫⁻ X, W (X, ω) ∂K ω).toReal
        refine ENNReal.toReal_pos ?_ ?_
        · rw [← hr]; exact ENNReal.div_ne_zero.2 ⟨hp.1, hp.2.2.2⟩
        · rw [← hr]; exact (ENNReal.div_lt_top hp.2.1 hp.2.2.1).ne
      have hk : |∫ X, Φ ω X ∂K ω| ≤ M := by
        have h := norm_integral_le_of_norm_le_const (μ := K ω) (f := Φ ω) (C := M)
          (Eventually.of_forall fun X => (Real.norm_eq_abs _).symm ▸ hΦM ω X)
        simpa [Real.norm_eq_abs] using h
      rw [integral_eq_parts (hΦω ω) (hΦM ω)] at hk
      rw [hi.2.2, ← hK, integral_eq_parts (hΦω ω) (hΦM ω)]
      have h := tested_real (y := (∫⁻ X, ENNReal.ofReal (Φ ω X) * W (X, ω) ∂K ω).toReal -
        (∫⁻ X, ENNReal.ofReal (-Φ ω X) * W (X, ω) ∂K ω).toReal) hq0 hk
      refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hM0 (by positivity)),
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hM0,
        ENNReal.ofReal_mul (abs_nonneg _)]
    -- the three square bounds
    have hsq1 : ∫⁻ ω in B, ENNReal.ofReal |Dev ω| ^ 2 ∂P ≤
        ENNReal.ofReal ((M * Real.sqrt (4 * Kp * C₁) * Real.sqrt pB / Real.sqrt L) ^ 2) := by
      have h := junction_tested_conditional hH' hCf hInd' K hKm hW hmean hF1 hZ hΦ hΦM
        (R := fun _ => 1) measurable_const hBH
      have hp1 := hprof d v hw l hl hdl Ω P ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗
        hνH hExt hInd hmass B hB
      simp only [ENNReal.rpow_one] at hp1
      calc _ = ∫⁻ ω in B, 1 * ENNReal.ofReal (Dev ω ^ 2) ∂P := by
            refine lintegral_congr fun ω => ?_
            rw [one_mul, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        _ ≤ _ := h
        _ = ∫⁻ ω in B, ENNReal.ofReal (4 * Kp * M ^ 2 / L) *
              junctionProfile η d v ξ I s t ν a b ω ∂P := by
            refine lintegral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [hΛ] with ω hΛω
            rw [one_mul, hc4, hΛω]
        _ = ENNReal.ofReal (4 * Kp * M ^ 2 / L) *
              ∫⁻ ω in B, junctionProfile η d v ξ I s t ν a b ω ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (4 * Kp * M ^ 2 / L) * (ENNReal.ofReal C₁ * P B) :=
            mul_le_mul_right hp1 _
        _ = _ := by
            rw [hPB, ← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hpB0,
              Real.sq_sqrt hL.le]
            ring
    have hsq2 : ∫⁻ ω in B, ENNReal.ofReal (q ω)⁻¹ ^ 2 ∂P ≤
        ENNReal.ofReal ((Real.sqrt C₂ * Real.sqrt pB) ^ 2) := by
      have hi2 := hinv d v hw l hl hdl Ω P ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗
        hνH hExt hInd hmass B hB
      calc _ = ∫⁻ ω in B, (mass η d v ξ I s t ν ω /
              mass η d v ξ (I \ middleHalf a b) s t ν ω) ^ (-2 : ℝ) ∂P := by
            refine lintegral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [hratio, hpos] with ω hr hp
            show ENNReal.ofReal ((∫⁻ X, W (X, ω) ∂K ω).toReal)⁻¹ ^ 2 = _
            rw [← hr]
            exact tested_inv_sq (ENNReal.div_ne_zero.2 ⟨hp.1, hp.2.2.2⟩)
              (ENNReal.div_lt_top hp.2.1 hp.2.2.1).ne
        _ ≤ ENNReal.ofReal C₂ * P B := hi2
        _ = _ := by
            rw [hPB, ← ENNReal.ofReal_mul hC₂.le, mul_pow, Real.sq_sqrt hC₂.le,
              Real.sq_sqrt hpB0]
    have hsq3 : ∫⁻ ω in B, ENNReal.ofReal |q ω - 1| ^ 2 ∂P ≤
        ENNReal.ofReal ((Real.sqrt C₃ * Real.sqrt pB / Real.sqrt L) ^ 2) := by
      have hc3 := hco d v hw l hl hdl Ω P ξ hξ I s t hst hI hIb ν hν a b hsa hab hbt hD4 𝓗
        hνH hExt hInd hmass B hB
      calc _ = ∫⁻ ω in B, ENNReal.ofReal (((mass η d v ξ I s t ν ω /
              mass η d v ξ (I \ middleHalf a b) s t ν ω).toReal - 1) ^ 2) ∂P := by
            refine lintegral_congr_ae (ae_restrict_of_ae ?_)
            filter_upwards [hratio] with ω hr
            show ENNReal.ofReal |(∫⁻ X, W (X, ω) ∂K ω).toReal - 1| ^ 2 = _
            rw [← hr, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        _ ≤ ENNReal.ofReal (C₃ / L) * P B := hc3
        _ = _ := by
            rw [hPB, ← ENNReal.ofReal_mul (by positivity), div_pow, mul_pow,
              Real.sq_sqrt hC₃.le, Real.sq_sqrt hpB0, Real.sq_sqrt hL.le]
            ring_nf
    have hcs1 := lintegral_mul_le_of_sq hFm.aemeasurable hGm.aemeasurable (by positivity)
      (by positivity) hsq1 hsq2
    have hcs2 := lintegral_mul_le_of_sq hHm.aemeasurable hGm.aemeasurable (by positivity)
      (by positivity) hsq3 hsq2
    calc _ ≤ ∫⁻ ω in B, (ENNReal.ofReal |Dev ω| * ENNReal.ofReal (q ω)⁻¹ +
          ENNReal.ofReal M * (ENNReal.ofReal |q ω - 1| * ENNReal.ofReal (q ω)⁻¹)) ∂P :=
          lintegral_mono_ae (ae_restrict_of_ae hpt)
      _ = (∫⁻ ω in B, ENNReal.ofReal |Dev ω| * ENNReal.ofReal (q ω)⁻¹ ∂P) +
          ENNReal.ofReal M * ∫⁻ ω in B, ENNReal.ofReal |q ω - 1| * ENNReal.ofReal (q ω)⁻¹ ∂P := by
          rw [lintegral_add_left (f := fun ω => ENNReal.ofReal |Dev ω| * ENNReal.ofReal (q ω)⁻¹)
            (hFm.mul hGm), lintegral_const_mul (f := fun ω =>
              ENNReal.ofReal |q ω - 1| * ENNReal.ofReal (q ω)⁻¹) _ (hHm.mul hGm)]
      _ ≤ ENNReal.ofReal (M * Real.sqrt (4 * Kp * C₁) * Real.sqrt pB / Real.sqrt L *
            (Real.sqrt C₂ * Real.sqrt pB)) + ENNReal.ofReal M *
          ENNReal.ofReal (Real.sqrt C₃ * Real.sqrt pB / Real.sqrt L *
            (Real.sqrt C₂ * Real.sqrt pB)) := add_le_add hcs1 (mul_le_mul_right hcs2 _)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_add (by positivity) (by positivity),
            hPB, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr2 : Real.sqrt pB * Real.sqrt pB = pB := Real.mul_self_sqrt hpB0
          set Q := Real.sqrt (4 * Kp * C₁) * Real.sqrt C₂ + Real.sqrt C₃ * Real.sqrt C₂
          have hQ : 0 ≤ Q := by positivity
          calc _ = Q * (M * (Real.sqrt pB * Real.sqrt pB)) / Real.sqrt L := by ring
            _ ≤ (4 * Kp + Q) * (M * (Real.sqrt pB * Real.sqrt pB)) / Real.sqrt L := by
                gcongr
                linarith
            _ = _ := by rw [hr2]; ring
end KPZ.SHF
