module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Semigroup
public import Mathlib.Analysis.Calculus.Deriv.Slope
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Martingale
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.FlowLinearization
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.NoiseEnergy
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Right derivative of the second moment

The right derivative of the second moment of the conditional mean is the expected
dual energy in (2.5), at every interior time.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

private theorem hasDerivWithinAt_of_step {f : ℝ → ℝ} {r e : ℝ}
    (hf : Tendsto (fun τ : ℝ => (f (r + τ) - f r) / τ) (𝓝[>] 0) (𝓝 e)) :
    HasDerivWithinAt f e (Ioi r) r := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Ioi r from lt_irrefl r)).2
  have ht : Tendsto (fun q : ℝ => q - r) (𝓝[>] r) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hC : Continuous (fun q : ℝ => q - r) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hC.tendsto r).mono_left nhdsWithin_le_nhds
    · have h : ∀ᶠ q in 𝓝[>] r, r < q := self_mem_nhdsWithin
      exact h.mono fun _ hq => sub_pos.2 hq
  apply (hf.comp ht).congr'
  exact Eventually.of_forall fun q => by
    change (f (r + (q - r)) - f r) / (q - r) = slope f r q
    rw [show r + (q - r) = q by ring, slope_def_field]

/-- The expected energy is the interior right derivative of the second moment in (2.5). -/
public theorem average_secondMoment_right
    (h1 : Foundations.SmoothStart.Stmt) (h2 : Foundations.SemigroupDerivative.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {Φ : Height → ℝ} (hΦ : ContDiff ℝ 1 (onTorus l Φ))
    {K : ℝ≥0} (hK : LipschitzWith K (onTorus l Φ)) {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    let H (q : ℝ) := periodicFlow η d v ξ q h
    let U := average η d v P ξ Φ
    let N := averageDeriv η d v P ξ Φ
    HasDerivWithinAt (fun q => ∫ ω, (U (t - q) (H q ω)) ^ 2 ∂P)
      (∫ ω, dualEnergy η d v l (N (t - r) (H r ω)) ∂P) (Ioi r) r := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have := secondCountable_height hl hlt
  let H (q : ℝ) := periodicFlow η d v ξ q h
  let U := average η d v P ξ Φ
  let N := averageDeriv η d v P ξ Φ
  let M (q : ℝ) (ω : Ω) := U (t - q) (H q ω)
  let A := Foundations.flowTimeSigma ξ 0 r
  let : MeasurableSpace Ω := mΩ
  let E := ∫ ω, dualEnergy η d v l (N (t - r) (H r ω)) ∂P
  have hA : A ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have htr := sub_pos.2 hrt
  have ht : 0 ≤ t := (hr.trans hrt).le
  obtain ⟨_, hN, hU, hcont, _⟩ := average_derivative_properties (η := η) h2 hd hv hdl hlt hξ hΦ hK
  have hI := (memLp_observation (η := η) h1 hd hv hdl hlt hξ hp hK ht).integrable one_le_two
  have hH (q : ℝ) (hq : 0 ≤ q) : MemLp (H q) 2 P :=
    memLp_periodicFlow h1 hd hv hdl hlt hξ hp hq
  have hM (q : ℝ) (hq : 0 ≤ q) (hqt : q ≤ t) : MemLp (M q) 2 P :=
    memLp_lipschitz_height (hH q hq) (hU _ (sub_nonneg.2 hqt))
  let B (τ : ℝ) (ω : Ω) := U (t - r - τ) (H r ω)
  let G (τ : ℝ) (ω : Ω) := N (t - r) (H r ω)
      ((Real.sqrt τ)⁻¹ • stripNoise η d v ξ hl hlt r (r + τ) ω)
  let Q (τ : ℝ) : Ω → ℝ := (Real.sqrt τ)⁻¹ • (M (r + τ) - M r)
  let R (τ : ℝ) : Ω → ℝ := (Real.sqrt τ)⁻¹ • (M (r + τ) - B τ) - G τ
  have hNm : Measurable (fun p : PeriodicHeight l × PeriodicHeight l => N (t - r) p.1 p.2) := by
    apply (continuous_eval_family (N (t - r)) (hN _ htr.le) (fun z => ?_)).measurable
    exact (hcont z).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨htr.le, mem_univ _⟩)
  have hG (τ : ℝ) (hτ : 0 < τ) :
      MemLp (G τ) 2 P ∧ P[G τ | A] =ᵐ[P] 0 ∧ (∫ ω, G τ ω ^ 2 ∂P) = E := by
    have hg := normalizedNoise_energy (η := η) h1 hd hv hdl hlt hξ hp hr.le
      (lt_add_of_pos_right r hτ) (N (t - r)) hNm (hN _ htr.le)
    simpa only [G, H, A, E, add_sub_cancel_left] using hg
  have hE : 0 ≤ E := by
    rw [← (hG 1 zero_lt_one).2.2]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hpτ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < t - r :=
    hpτ.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds htr))
  have hMem (τ : ℝ) (hτ : 0 < τ ∧ τ < t - r) :
      MemLp (Q τ) 2 P ∧ MemLp (R τ) 2 P := by
    have hrt' : r + τ ≤ t := by linarith only [hτ.2]
    have hm' := hM (r + τ) (add_nonneg hr.le hτ.1.le) hrt'
    have hb : MemLp (B τ) 2 P :=
      memLp_lipschitz_height (hH r hr.le) (hU _ (sub_nonneg.2 hτ.2.le))
    exact ⟨(hm'.sub (hM r hr.le hrt.le)).const_smul _,
      ((hm'.sub hb).const_smul _).sub (hG τ hτ.1).1⟩
  have hCe (τ : ℝ) (hτ : 0 < τ ∧ τ < t - r) :
      Q τ - G τ =ᵐ[P] R τ - P[R τ | A] := by
    have hrt' : r + τ ≤ t := by linarith only [hτ.2]
    have hm' := hM (r + τ) (add_nonneg hr.le hτ.1.le) hrt'
    have hb : MemLp (B τ) 2 P :=
      memLp_lipschitz_height (hH r hr.le) (hU _ (sub_nonneg.2 hτ.2.le))
    obtain ⟨X, hX, he⟩ := ae_periodicFlow_past (η := η) hd hv hdl hlt hξ hp hr.le
    have hBm : AEStronglyMeasurable[A] (B τ) P :=
      ((hU _ (sub_nonneg.2 hτ.2.le)).continuous.measurable.comp hX).stronglyMeasurable
        |>.aestronglyMeasurable.congr (he.mono fun _ hw => congrArg (U (t - r - τ)) hw.symm)
    have hce := average_martingale hd hv hdl hlt hξ hp (hK.continuous) hr.le
      (le_add_of_nonneg_right hτ.1.le) hrt' hI
    exact centered_normalized_error hA hm' hb hBm (hG τ hτ.1).1 hce (hG τ hτ.1).2.1 _
  have hR : Tendsto (fun τ : ℝ => lpNorm (R τ) 2 P) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_lpNorm_two_zero (hsmall.mono fun τ hτ => (hMem τ hτ).2)
    apply (flow_increment_remainder_sq h1 h2 hd hv hdl hlt hξ hp hΦ hK hr hrt).congr'
    exact Eventually.of_forall fun τ => lintegral_congr_ae (ae_of_all _ fun ω => by
      change ‖(U (t - r - τ) (H (r + τ) ω) - U (t - r - τ) (H r ω) -
        N (t - r) (H r ω) (stripNoise η d v ξ hl hlt r (r + τ) ω)) / Real.sqrt τ‖ₑ ^ 2 =
        ‖R τ ω‖ₑ ^ 2
      congr 2
      simp only [R, M, B, G, Pi.sub_apply, Pi.smul_apply, map_smul, smul_eq_mul]
      rw [show t - (r + τ) = t - r - τ by ring, div_eq_inv_mul, mul_sub])
  have hQ : Tendsto (fun τ => lpNorm (Q τ - G τ) 2 P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun τ => 2 * lpNorm (R τ) 2 P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hR.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) ?_ ht
    filter_upwards [hsmall] with τ hτ
    rw [← toReal_eLpNorm, eLpNorm_congr_ae (hCe τ hτ), toReal_eLpNorm]
    exact lpNorm_centered_le (m := A) (hMem τ hτ).2
  have hSq := tendsto_integral_sq_of_lpNorm_sub hE (hsmall.mono fun τ hτ => (hMem τ hτ).1)
    (hpτ.mono fun τ hτ => (hG τ hτ).1) (hpτ.mono fun τ hτ => (hG τ hτ).2.2) hQ
  change HasDerivWithinAt (fun q => ∫ ω, M q ω ^ 2 ∂P) E (Ioi r) r
  apply hasDerivWithinAt_of_step
  apply hSq.congr'
  filter_upwards [hsmall] with τ hτ
  have hrt' : r + τ ≤ t := by linarith only [hτ.2]
  have hce := average_martingale hd hv hdl hlt hξ hp hK.continuous hr.le
    (le_add_of_nonneg_right hτ.1.le) hrt' hI
  rw [integral_sq_sub_of_condExp hA (hM r hr.le hrt.le)
    (hM (r + τ) (add_nonneg hr.le hτ.1.le) hrt') hce]
  simp only [Q, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_pow, inv_pow, Real.sq_sqrt hτ.1.le,
    integral_const_mul, div_eq_inv_mul]

end KPZ.HelfferSjostrand.Energy
