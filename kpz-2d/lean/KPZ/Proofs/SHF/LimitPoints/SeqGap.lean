module

public import KPZ.Proofs.SHF.LimitPoints.SeqScale
public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.LimitPoints.Coordinates
import KPZ.Proofs.SHF.Modulus
import KPZ.Proofs.Foundations.RandomMeasure.VagueTopology
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Limits along `𝒮(θ)`: the gap of a moving change of scale

Along strengths `v_k → 0` and scales `λ_k → 1`, the pairing `𝒵^k_{s,t}(f)` of the reference
kernels minus `λ_k² 𝒵^k_{s/λ_k², t/λ_k²}(f(λ_k ·))` tends to zero in probability
(`tendsto_scaleGap`; "the θ_*-kernels equicontinuous in probability in `(s, t)`,
uniformly in `k`"). The gap is
* the time move `𝒵_{s,t}(f) - 𝒵_{s',t'}(f)`, small by the time modulus `KPZ.SHF.timeModulus`;
* `𝒵_{s',t'}(f - f(λ ·))`, small since `f(λ ·) → f` uniformly with supports in a fixed ball `K`
  and `E 𝒵_{s',t'}(K) ≤ |K₁|`;
* `(1 - λ²) 𝒵_{s',t'}(f(λ ·))`, small for the same reason.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitPointsProof

open KPZ.RandomMeasure

/-- The pairings of the kernel flows are almost everywhere measurable. -/
public theorem aemeasurable_pairing {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s < t) (f : C_c(Plane × Plane, ℝ)) :
    AEMeasurable (pairing (kernelFlow η d v ξ) s t f) P :=
  ((continuous_vaguePairing f).measurable.comp
    (measurable_coord (η := η) hd hv hξ hst)).aemeasurable.congr
    (ae_vaguePairing_coord hd hv hξ hst f)

/-- `|∫ h dμ| ≤ c μ(K)` when `|h| ≤ c` and `h` vanishes off `K`. -/
theorem ofReal_abs_integral_le (μ : Measure (Plane × Plane)) {h : Plane × Plane → ℝ}
    {K : Set (Plane × Plane)} (hK : MeasurableSet K) {c : ℝ} (hb : ∀ z, |h z| ≤ c)
    (h0 : ∀ z ∉ K, h z = 0) :
    ENNReal.ofReal |∫ z, h z ∂μ| ≤ ENNReal.ofReal c * μ K := by
  rw [← Real.enorm_eq_ofReal_abs, ← lintegral_indicator_const hK]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
  rw [Real.enorm_eq_ofReal_abs]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
    exact ENNReal.ofReal_le_ofReal (hb z)
  · rw [indicator_of_notMem hz, h0 z hz, abs_zero, ENNReal.ofReal_zero]

theorem min_one_abs_add_le (a b c : ℝ) : min 1 |a + b + c| ≤ min 1 |a| + |b| + |c| := by
  have h := abs_add_three a b c
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  rcases le_total 1 |a| with h1 | h1
  · rw [min_eq_left h1]
    linarith [min_le_left 1 |a + b + c|]
  · rw [min_eq_right h1]
    exact (min_le_right _ _).trans h

/-- **Markov's inequality along a sequence**: if the truncated means of `D_k` tend to zero, then
`D_k → 0` in probability. -/
public theorem tendsto_measure_of_truncMean {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {D : ∀ k, Ω k → ℝ} (hD : ∀ k, AEMeasurable (D k) (P k))
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop,
      ∫⁻ ω, ENNReal.ofReal (min 1 |D k ω|) ∂P k ≤ ENNReal.ofReal e)
    {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun k => P k {ω | δ < |D k ω|}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun b hb => ?_
  by_cases hbt : b = ⊤
  · exact Eventually.of_forall fun _ => hbt ▸ le_top
  set c := min 1 δ with hcdef
  have hc : 0 < c := lt_min one_pos hδ
  have hb' : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbt
  filter_upwards [h (b.toReal * c) (by positivity)] with k hk
  have hae : AEMeasurable (fun ω => ENNReal.ofReal (min 1 |D k ω|)) (P k) :=
    (ENNReal.measurable_ofReal.comp
      (continuous_const.min continuous_abs).measurable).comp_aemeasurable (hD k)
  have hsub : {ω | δ < |D k ω|} ⊆
      {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (min 1 |D k ω|)} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (min_le_min_left 1 (le_of_lt hω))
  calc P k {ω | δ < |D k ω|}
      ≤ (∫⁻ ω, ENNReal.ofReal (min 1 |D k ω|) ∂P k) / ENNReal.ofReal c :=
        (measure_mono hsub).trans (meas_ge_le_lintegral_div hae
          (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (b.toReal * c) / ENNReal.ofReal c := by gcongr
    _ = b := by
        rw [← ENNReal.ofReal_div_of_pos hc, mul_div_cancel_right₀ _ hc.ne',
          ENNReal.ofReal_toReal hbt]

/-- The gap of the change of scale at one sample point: the time move plus `e₁ + e₁` times the
mass of `K`, when the measure at the moved times is locally finite. -/
theorem ofReal_gap_le (μ μ' : Measure (Plane × Plane)) [IsLocallyFiniteMeasure μ']
    (f : C_c(Plane × Plane, ℝ)) {lam : ℝ} (hlam : lam ≠ 0) {K : Set (Plane × Plane)}
    (hK : MeasurableSet K) {e₁ M : ℝ}
    (hclose : ∀ z, |f z - f (lam • z)| ≤ e₁) (hM : ∀ z, |f z| ≤ M)
    (hCM : |1 - lam ^ 2| * M ≤ e₁) (hout : ∀ z ∉ K, f z = 0 ∧ f (lam • z) = 0) :
    ENNReal.ofReal (min 1 |∫ z, f z ∂μ - lam ^ 2 * ∫ z, testScale lam hlam f z ∂μ'|) ≤
      ENNReal.ofReal (min 1 |∫ z, f z ∂μ - ∫ z, f z ∂μ'|) + ENNReal.ofReal (e₁ + e₁) * μ' K := by
  have hi : Integrable f μ' :=
    (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport
  have hi' : Integrable (fun z => f (lam • z)) μ' :=
    (map_continuous (testScale lam hlam f)).integrable_of_hasCompactSupport
      (testScale lam hlam f).hasCompactSupport
  set A := ∫ z, f z ∂μ - ∫ z, f z ∂μ'
  set B := ∫ z, (f z - f (lam • z)) ∂μ'
  set C := ∫ z, (1 - lam ^ 2) * f (lam • z) ∂μ'
  have hD : ∫ z, f z ∂μ - lam ^ 2 * ∫ z, testScale lam hlam f z ∂μ' = A + B + C := by
    simp only [testScale_apply, A, B, C]
    rw [integral_sub hi hi', integral_const_mul]
    ring
  have hB : ENNReal.ofReal |B| ≤ ENNReal.ofReal e₁ * μ' K :=
    ofReal_abs_integral_le μ' hK hclose fun z hz => by
      rw [(hout z hz).1, (hout z hz).2, sub_zero]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC : ENNReal.ofReal |C| ≤ ENNReal.ofReal e₁ * μ' K := by
    refine (ofReal_abs_integral_le μ' hK (c := |1 - lam ^ 2| * M) (fun z => ?_)
      fun z hz => by rw [(hout z hz).2, mul_zero]).trans ?_
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCM) _
  rw [hD]
  calc ENNReal.ofReal (min 1 |A + B + C|)
      ≤ ENNReal.ofReal (min 1 |A| + |B| + |C|) :=
        ENNReal.ofReal_le_ofReal (min_one_abs_add_le A B C)
    _ = ENNReal.ofReal (min 1 |A|) + ENNReal.ofReal |B| + ENNReal.ofReal |C| := by
        rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add (le_min zero_le_one (abs_nonneg _)) (abs_nonneg _)]
    _ ≤ ENNReal.ofReal (min 1 |A|) + ENNReal.ofReal e₁ * μ' K + ENNReal.ofReal e₁ * μ' K :=
        add_le_add (add_le_add le_rfl hB) hC
    _ = _ := by
        have he₁ : 0 ≤ e₁ := (mul_nonneg (abs_nonneg _) hM0).trans hCM
        rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add he₁ he₁]

/-- **The truncated mean of the gap** of the change of scale is eventually small. -/
theorem eventually_truncMean_scaleGap (η : Mollifier) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (hlam1 : Tendsto lam atTop (𝓝 1)) {s t : ℝ} (hst : s < t) (f : C_c(Plane × Plane, ℝ))
    {e : ℝ} (he : 0 < e) : ∀ᶠ k in atTop,
      ∫⁻ ω, ENNReal.ofReal (min 1
        |pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) s t f ω - lam k ^ 2 *
          pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (s / lam k ^ 2) (t / lam k ^ 2)
            (testScale (lam k) (hlam k).ne' f) ω|) ∂N.P k ≤ ENNReal.ofReal e := by
  obtain ⟨r, -, hr⟩ := testScale_support f
  obtain ⟨M, hM⟩ := (map_continuous f).bounded_above_of_compact_support f.hasCompactSupport
  set K : Set (Plane × Plane) := Metric.closedBall 0 (2 * r)
  have hK : IsCompact K := isCompact_closedBall _ _
  set V : ℝ≥0∞ := volume (Prod.fst '' K)
  have hV : V ≠ ⊤ := (hK.image continuous_fst).measure_lt_top.ne
  set e₁ : ℝ := e / (3 * (V.toReal + 1)) with he₁def
  have he₁ : 0 < e₁ := by positivity
  have he₁V : e₁ * (V.toReal + 1) = e / 3 := by
    rw [he₁def]
    field_simp
  obtain ⟨ρ, hρ, hclose⟩ := exists_testScale_close f he₁
  obtain ⟨δm, hδm, hmod⟩ := timeModulus η f s t hst (e / 3) (by positivity)
  have hsq : Tendsto (fun k => lam k ^ 2) atTop (𝓝 1) := by simpa using hlam1.pow 2
  have hs' : Tendsto (fun k => s / lam k ^ 2) atTop (𝓝 s) := by
    have h := (tendsto_const_nhds (x := s)).div hsq one_ne_zero
    rw [div_one] at h
    exact h
  have ht' : Tendsto (fun k => t / lam k ^ 2) atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := t)).div hsq one_ne_zero
    rw [div_one] at h
    exact h
  have hC : Tendsto (fun k => |1 - lam k ^ 2| * M) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq).abs.mul_const M
  filter_upwards [hv0.eventually (Iic_mem_nhds one_pos),
    Metric.tendsto_nhds.1 hlam1 (min ρ (1 / 2)) (by positivity),
    Metric.tendsto_nhds.1 hs' δm hδm, Metric.tendsto_nhds.1 ht' δm hδm,
    hC.eventually (Iic_mem_nhds he₁)] with k hk1 hkl hks hkt hkC
  rw [Real.dist_eq] at hkl hks hkt
  have hl1 : |lam k - 1| < ρ := hkl.trans_le (min_le_left _ _)
  have hl2 : 1 / 2 ≤ lam k := by
    have := hkl.trans_le (min_le_right _ _)
    linarith [neg_abs_le (lam k - 1)]
  have hξ := (N.white k).toIsWhiteNoise
  have hd : 0 < refCutoff (v k) := Real.exp_pos _
  have hst' : s / lam k ^ 2 < t / lam k ^ 2 := div_lt_div_of_pos_right hst (by positivity)
  have hKm : Measurable fun ω =>
      kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) (s / lam k ^ 2) (t / lam k ^ 2) ω K :=
    (Measure.measurable_coe hK.measurableSet).comp (measurable_kernelFlow hd (hv k).le hξ hst')
  have hout : ∀ z ∉ K, f z = 0 ∧ f (lam k • z) = 0 := fun z hz => by
    refine hr (lam k) hl2 z ?_
    simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
  have hpt : ∀ᵐ ω ∂N.P k, ENNReal.ofReal (min 1
      |pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) s t f ω - lam k ^ 2 *
        pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (s / lam k ^ 2) (t / lam k ^ 2)
          (testScale (lam k) (hlam k).ne' f) ω|) ≤
      ENNReal.ofReal (min 1
        |pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) s t f ω -
          pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (s / lam k ^ 2)
            (t / lam k ^ 2) f ω|) +
      ENNReal.ofReal (e₁ + e₁) *
        kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) (s / lam k ^ 2) (t / lam k ^ 2) ω K := by
    filter_upwards [ae_locallyFinite (η := η) hd (hv k).le hξ hst'] with ω hω
    exact ofReal_gap_le (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) s t ω)
      (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) (s / lam k ^ 2) (t / lam k ^ 2) ω)
      f (hlam k).ne' hK.measurableSet (hclose (lam k) hl1)
      (fun z => Real.norm_eq_abs (f z) ▸ hM z) hkC hout
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (min 1
        |pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) s t f ω -
          pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (s / lam k ^ 2)
            (t / lam k ^ 2) f ω|) +
      ENNReal.ofReal (e₁ + e₁) *
        kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) (s / lam k ^ 2) (t / lam k ^ 2) ω K)
        ∂N.P k := lintegral_mono_ae hpt
    _ = ∫⁻ ω, ENNReal.ofReal (min 1
        |pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) s t f ω -
          pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (s / lam k ^ 2)
            (t / lam k ^ 2) f ω|) ∂N.P k +
      ENNReal.ofReal (e₁ + e₁) * ∫⁻ ω,
        kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) (s / lam k ^ 2) (t / lam k ^ 2) ω K
          ∂N.P k := by
        rw [lintegral_add_right _ (hKm.const_mul _), lintegral_const_mul _ hKm]
    _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e₁ + e₁) * V :=
        add_le_add (hmod (v k) (hv k) hk1 (N.Ω k) (N.P k) (N.ξ k) (N.white k) _ _ hks hkt)
          (mul_le_mul' le_rfl (lintegral_kernelFlow_le hd (hv k).le hξ hst' hK))
    _ ≤ ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [ENNReal.toReal_nonneg (a := V)]

/-- **The gap of a moving change of scale tends to zero in probability.** -/
public theorem tendsto_scaleGap (η : Mollifier) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    (hlam1 : Tendsto lam atTop (𝓝 1)) {s t : ℝ} (hst : s < t) (f : C_c(Plane × Plane, ℝ))
    {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun k => N.P k {ω | δ <
      |pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) s t f ω - lam k ^ 2 *
        pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) (s / lam k ^ 2) (t / lam k ^ 2)
          (testScale (lam k) (hlam k).ne' f) ω|}) atTop (𝓝 0) := by
  refine tendsto_measure_of_truncMean (fun k => ?_)
    (fun e he => eventually_truncMean_scaleGap η hv hv0 N hlam hlam1 hst f he) hδ
  have hξ := (N.white k).toIsWhiteNoise
  have hd : 0 < refCutoff (v k) := Real.exp_pos _
  have hst' : s / lam k ^ 2 < t / lam k ^ 2 := div_lt_div_of_pos_right hst (by
    have := hlam k
    positivity)
  exact (aemeasurable_pairing hd (hv k).le hξ hst f).sub
    ((aemeasurable_pairing hd (hv k).le hξ hst' _).const_mul _)

end KPZ.SHF.LimitPointsProof
