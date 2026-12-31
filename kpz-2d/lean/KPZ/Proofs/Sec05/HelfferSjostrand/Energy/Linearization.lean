module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Taylor

/-!
# The centered increment estimate

For (2.5), the squared error of the linear approximation divided by the time step tends
to zero. One part of the estimate uses the fixed law of the normalized noise. The other
uses the second moment bound for the integrated drift.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem taylor_with_drift_bound (U : E → ℝ) (N : E →L[ℝ] ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hLip : ∀ x y, ‖U y - U x‖ ≤ K * ‖y - x‖)
    {c : ℝ} (hc : 0 < c) (x y w : E) :
    ‖(U y - U x) / c - N (c⁻¹ • w)‖ₑ ^ 2 ≤
      2 * (‖(U (x + w) - U x) / c - N (c⁻¹ • w)‖ₑ ^ 2 +
        ENNReal.ofReal (K / c) ^ 2 * ‖y - x - w‖ₑ ^ 2) := by
  let a := (U (x + w) - U x) / c - N (c⁻¹ • w)
  let b := (U y - U (x + w)) / c
  have he : (U y - U x) / c - N (c⁻¹ • w) = a + b := by dsimp [a, b]; ring
  have hB : ‖b‖ ≤ (K / c) * ‖y - x - w‖ := by
    dsimp only [b]
    rw [norm_div, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc,
      ← sub_add_eq_sub_sub]
    exact hLip (x + w) y
  have hsq : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ((K / c) * ‖y - x - w‖) ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
      ((by nlinarith only [sq_nonneg (‖a‖ - ‖b‖)] :
        (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)).trans (by
          gcongr))
  rw [he]
  change ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + _)
  rw [← ofReal_norm (a + b), ← ofReal_norm a, ← ofReal_norm (y - x - w),
    ← mul_pow, ← ENNReal.ofReal_mul (div_nonneg hK hc.le)]
  simp_rw [← ENNReal.ofReal_pow (norm_nonneg (a + b)), ← ENNReal.ofReal_pow (norm_nonneg a),
    ← ENNReal.ofReal_pow (mul_nonneg (div_nonneg hK hc.le) (norm_nonneg _)),
    ← ENNReal.ofReal_add (sq_nonneg ‖a‖) (sq_nonneg _)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal hsq

/-- The expectation `E|(U_τ(Y_τ) - U_τ(X) - N(X) W_τ)/√τ|²` tends to zero as `τ ↓ 0` under the
derivative continuity and Lipschitz bounds, a fixed joint law of `(X, W_τ/√τ)` with
square-integrable second coordinate, and `E‖Y_τ - X - W_τ‖² ≤ Cτ²`. -/
public theorem lintegral_increment_remainder_sq
    (X : Ω → E) (Y W : ℝ → Ω → E) (U : ℝ → E → ℝ) (D : ℝ → E → E →L[ℝ] ℝ)
    (N : E → E →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hU : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ y, HasFDerivAt (U τ) (D τ y) y)
    (hLip : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x y, ‖U τ y - U τ x‖ ≤ K * ‖y - x‖)
    (hN : ∀ x, ‖N x‖ ≤ K)
    (hnear : ∀ x, ∀ e > 0, ∃ δ > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ y, ‖y - x‖ < δ → ‖D τ y - D τ x‖ ≤ e)
    (hdir : ∀ x z, Tendsto (fun τ => D τ x z) (𝓝[>] (0 : ℝ)) (𝓝 (N x z)))
    (hm : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Continuous (U τ))
    (hmN : Measurable (fun p : E × E => N p.1 p.2))
    (hmX : Measurable X)
    (hmW : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Measurable (W τ))
    (ν : Measure (E × E)) (hZ : ∫⁻ p, ‖p.2‖ₑ ^ 2 ∂ν < ⊤)
    (hlaw : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      P.map (fun ω => (X ω, (Real.sqrt τ)⁻¹ • W τ ω)) = ν)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hDrift : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∫⁻ ω, ‖Y τ ω - X ω - W τ ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal τ ^ 2 * C) :
    Tendsto (fun τ : ℝ => ∫⁻ ω,
      ‖(U τ (Y τ ω) - U τ (X ω) - N (X ω) (W τ ω)) / Real.sqrt τ‖ₑ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let R (τ : ℝ) (p : E × E) :=
    (U τ (p.1 + Real.sqrt τ • p.2) - U τ p.1) / Real.sqrt τ - N p.1 p.2
  have hRm : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Measurable (R τ) := by
    filter_upwards [hm] with τ hc
    exact (((hc.measurable.comp
      (measurable_fst.add (measurable_snd.const_smul (Real.sqrt τ)))).sub
        (hc.measurable.comp measurable_fst)).div_const _).sub hmN
  have hc : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  have hTaylor : Tendsto (fun τ => ∫⁻ p, ‖R τ p‖ₑ ^ 2 ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    lintegral_taylor_sq_tendsto_zero (μ := ν) (U := U) (D := D) Prod.fst Prod.snd
      N hK hc (hp.mono fun _ h => Real.sqrt_pos.2 h) hU hLip
      (ae_of_all _ fun p => hN p.1) (ae_of_all _ fun p => hnear p.1)
      (ae_of_all _ fun p => hdir p.1 p.2) (hRm.mono fun _ h => h.aemeasurable) hZ
  let V (τ : ℝ) := ENNReal.ofReal K ^ 2 * ENNReal.ofReal τ * C
  have hV : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h₀ : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h₁ := ENNReal.Tendsto.const_mul h₀
      (a := ENNReal.ofReal K ^ 2) (Or.inr (by simp))
    have h₂ : Tendsto _ _ (𝓝 ((ENNReal.ofReal K ^ 2 * 0) * C)) :=
      ENNReal.Tendsto.mul_const h₁ (Or.inr hC.ne)
    simpa only [V, mul_zero, zero_mul] using h₂
  have hmajor : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∫⁻ ω, ‖(U τ (Y τ ω) - U τ (X ω) - N (X ω) (W τ ω)) / Real.sqrt τ‖ₑ ^ 2 ∂P ≤
        2 * ((∫⁻ p, ‖R τ p‖ₑ ^ 2 ∂ν) + V τ) := by
    filter_upwards [hp, hLip, hlaw, hmW, hRm, hDrift] with τ hτ hL hν hW hRmτ hDτ
    let c := Real.sqrt τ
    have hcpos : 0 < c := Real.sqrt_pos.2 hτ
    let p (ω : Ω) := (X ω, c⁻¹ • W τ ω)
    have hpm : Measurable p := hmX.prodMk (hW.const_smul _)
    have hRmap : (∫⁻ ω, ‖R τ (p ω)‖ₑ ^ 2 ∂P) = ∫⁻ q, ‖R τ q‖ₑ ^ 2 ∂ν := by
      rw [← lintegral_map ((hRmτ.enorm).pow_const _) hpm, hν]
    let B (ω : Ω) := ENNReal.ofReal (K / c) ^ 2 * ‖Y τ ω - X ω - W τ ω‖ₑ ^ 2
    have hB : ∫⁻ ω, B ω ∂P ≤ V τ := by
      change ∫⁻ ω, ENNReal.ofReal (K / c) ^ 2 * ‖Y τ ω - X ω - W τ ω‖ₑ ^ 2 ∂P ≤ _
      rw [lintegral_const_mul' _ _ (by simp)]
      refine (mul_le_mul_right hDτ _).trans_eq ?_
      rw [← ENNReal.ofReal_pow (div_nonneg hK hcpos.le), div_pow,
        show c ^ 2 = τ from Real.sq_sqrt hτ.le, ENNReal.ofReal_div_of_pos hτ,
        ENNReal.ofReal_pow hK, div_eq_mul_inv, pow_two (ENNReal.ofReal τ)]
      change _ = ENNReal.ofReal K ^ 2 * ENNReal.ofReal τ * C
      calc
        _ = (ENNReal.ofReal τ)⁻¹ * ENNReal.ofReal τ *
            (ENNReal.ofReal K ^ 2 * ENNReal.ofReal τ * C) := by ac_rfl
        _ = _ := by
          rw [ENNReal.inv_mul_cancel (by simp [hτ]) ENNReal.ofReal_ne_top, one_mul]
    calc
      _ ≤ ∫⁻ ω, 2 * (‖R τ (p ω)‖ₑ ^ 2 + B ω) ∂P := by
        apply lintegral_mono
        intro ω
        have hcw : c • (c⁻¹ • W τ ω) = W τ ω := smul_inv_smul₀ hcpos.ne' _
        have hh := taylor_with_drift_bound (U τ) (N (X ω)) hK hL hcpos (X ω) (Y τ ω) (W τ ω)
        change ‖(U τ (Y τ ω) - U τ (X ω) - N (X ω) (W τ ω)) / c‖ₑ ^ 2 ≤
          2 * (‖(U τ (X ω + c • (c⁻¹ • W τ ω)) - U τ (X ω)) / c -
            N (X ω) (c⁻¹ • W τ ω)‖ₑ ^ 2 + B ω)
        rw [hcw, sub_div, map_smul, smul_eq_mul, div_eq_inv_mul (N (X ω) (W τ ω))]
        simpa only [map_smul, smul_eq_mul] using hh
      _ = 2 * ((∫⁻ q, ‖R τ q‖ₑ ^ 2 ∂ν) + ∫⁻ ω, B ω ∂P) := by
        have hRmeas : Measurable (fun ω => ‖R τ (p ω)‖ₑ ^ 2) :=
          (hRmτ.comp hpm).enorm.pow_const _
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hRmeas, hRmap]
      _ ≤ _ := by gcongr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (h := fun τ => 2 * ((∫⁻ p, ‖R τ p‖ₑ ^ 2 ∂ν) + V τ))
  · simpa only [add_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (hTaylor.add hV) (a := 2) (Or.inr (by norm_num))
  · exact Eventually.of_forall fun _ => zero_le
  · exact hmajor

end KPZ.HelfferSjostrand.Energy
