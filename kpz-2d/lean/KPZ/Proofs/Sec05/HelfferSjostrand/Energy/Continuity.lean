module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Semigroup
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Martingale
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.NoiseEnergy
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Continuity of the second moment

The short-time drift and noise bounds control the second-moment increments in (2.5)
away from zero. At zero the bound follows from the second-moment continuity at the
deterministic initial height.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

private theorem normalizedNoise_integral_bound
    (h1 : Foundations.SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ a b : ℝ, a < b →
      ∫⁻ ω, ‖stripNoise η d v ξ hl hlt a b ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (b - a) * B := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Z := stripNoise η d v ξ hl hlt 0 1
  let B := ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P
  have hZ : MemLp Z 2 P := memLp_unit_stripNoise h1 hd hv hdl hlt hξ
  have hB : B < ⊤ := by
    have hh := ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)] at hh
    simpa only [B, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hh
  refine ⟨B, hB, fun a b hab => ?_⟩
  let W := stripNoise η d v ξ hl hlt a b
  let c := Real.sqrt (b - a)
  have hc : 0 < c := Real.sqrt_pos.2 (sub_pos.2 hab)
  have hm (r s : ℝ) : Measurable (stripNoise η d v ξ hl hlt r s) :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise r s
  have hmap := normalized_stripNoise_law (η := η) hd hv hdl hlt hξ hab
  have he : (∫⁻ ω, ‖c⁻¹ • W ω‖ₑ ^ 2 ∂P) = B := by
    have hz : Measurable (fun ω => c⁻¹ • W ω) := by
      change Measurable (c⁻¹ • stripNoise η d v ξ hl hlt a b)
      exact (hm a b).const_smul c⁻¹
    rw [← lintegral_map (measurable_enorm.pow_const 2) hz, hmap,
      lintegral_map (measurable_enorm.pow_const 2) (hm 0 1)]
  have hw (ω : Ω) : W ω = c • (c⁻¹ • W ω) := (smul_inv_smul₀ hc.ne' _).symm
  change (∫⁻ ω, ‖W ω‖ₑ ^ 2 ∂P) ≤ _
  calc
    _ = ∫⁻ ω, ‖c • (c⁻¹ • W ω)‖ₑ ^ 2 ∂P :=
      lintegral_congr fun ω => congrArg (fun z : PeriodicHeight l => ‖z‖ₑ ^ 2) (hw ω)
    _ ≤ ENNReal.ofReal (b - a) * B := le_of_eq (by
      have hEq (ω : Ω) : ‖c • (c⁻¹ • W ω)‖ₑ ^ 2 = ‖c‖ₑ ^ 2 * ‖c⁻¹ • W ω‖ₑ ^ 2 := by
        rw [enorm_smul, mul_pow]
      simp_rw [hEq]
      rw [lintegral_const_mul' _ _ (by simp), he, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_of_nonneg hc.le,
        Real.sq_sqrt (sub_nonneg.2 hab.le)])

private theorem tendsto_periodicFlow_zero (h1 : Foundations.SmoothStart.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h) :
    Tendsto (fun q : ℝ => lpNorm (periodicFlow η d v ξ q h - fun _ => toPeriodic l h) 2 P)
      (𝓝[>] 0) (𝓝 0) := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hq : ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < q := self_mem_nhdsWithin
  apply tendsto_lpNorm_two_zero (F := PeriodicHeight l)
    (hq.mono fun q hq' => (memLp_periodicFlow h1 hd hv hdl hlt hξ hp hq'.le).sub (memLp_const _))
  apply ((h1 η d v l hd hv hdl hlt Ω P ξ hξ h hp 2).2.2 (by decide)).congr'
  filter_upwards [hq] with q hq'
  apply lintegral_congr_ae
  filter_upwards [(Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 q hq'.le).2.2.1]
    with ω hω
  have hg := (hω _ hp).1
  let g : Height := flow η d v ξ 0 q h ω - h
  have hgp : IsPeriodic l g := fun a ha x => by
    change flow η d v ξ 0 q h ω (x + a) - h (x + a) = flow η d v ξ 0 q h ω x - h x
    rw [hg a ha x, hp a ha x]
  change (⨆ x, ‖g x‖ₑ) ^ 2 = ‖periodicFlow η d v ξ q h ω - toPeriodic l h‖ₑ ^ 2
  rw [periodicFlow, ← PeriodicHeight.toPeriodic_sub hl hlt hg hp, enorm_height_eq_iSup hl hlt hgp]

private theorem periodicFlow_increment_bound (h1 : Foundations.SmoothStart.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h) {r : ℝ} (hr : 0 < r) :
    let H (q : ℝ) := periodicFlow η d v ξ q h
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ a b, r ≤ a → a ≤ b →
      lpNorm (H b - H a) 2 P ≤ (b - a) * C + Real.sqrt (b - a) * B := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have := secondCountable_height hl hlt
  let H (q : ℝ) := periodicFlow η d v ξ q h
  obtain ⟨C, hC, hc⟩ := flow_drift_increment_sq (η := η) hd hv hdl hlt hξ hp hr
  obtain ⟨B, hB, hb⟩ := normalizedNoise_integral_bound (η := η) h1 hd hv hdl hlt hξ
  refine ⟨Real.sqrt C.toReal, Real.sqrt B.toReal, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    fun a b ha hab => ?_⟩
  rcases hab.eq_or_lt with rfl | hlt'
  · simp
  let W := stripNoise η d v ξ hl hlt a b
  let D := H b - H a - W
  have hm : Measurable W :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise a b
  have hWA : MemLp W 2 P := memLp_two_of_lintegral_enorm_sq hm.aestronglyMeasurable
    ((hb a b hlt').trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB))
  have hD : MemLp D 2 P := by
    exact (memLp_periodicFlow h1 hd hv hdl hlt hξ hp (hr.le.trans (ha.trans hab))).sub
      (memLp_periodicFlow h1 hd hv hdl hlt hξ hp (hr.le.trans ha)) |>.sub hWA
  have hdle : lpNorm D 2 P ≤ (b - a) * Real.sqrt C.toReal := by
    have h := lpNorm_two_le_sqrt hD
      (ENNReal.mul_lt_top (by finiteness) hC) (hc a b ha hab)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.2 hab)] using h
  have hwle : lpNorm W 2 P ≤ Real.sqrt (b - a) * Real.sqrt B.toReal := by
    have h := lpNorm_two_le_sqrt hWA (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) (hb a b hlt')
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
      Real.sqrt_mul (sub_nonneg.2 hab)] using h
  rw [← sub_add_cancel (H b - H a) W]
  exact (lpNorm_add_le hD (by norm_num)).trans (add_le_add hdle hwle)

/-- The second moment of the conditional mean in (2.5) is continuous on the full time interval. -/
public theorem continuousOn_average_secondMoment
    (h1 : Foundations.SmoothStart.Stmt) (h2 : Foundations.SemigroupDerivative.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {Φ : Height → ℝ} (hΦ : ContDiff ℝ 1 (onTorus l Φ))
    {K : ℝ≥0} (hK : LipschitzWith K (onTorus l Φ)) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun q => ∫ ω, (average η d v P ξ Φ (t - q) (periodicFlow η d v ξ q h ω)) ^ 2 ∂P)
      (Icc 0 t) := by
  let H (q : ℝ) := periodicFlow η d v ξ q h
  let U := average η d v P ξ Φ
  let M (q : ℝ) (ω : Ω) := U (t - q) (H q ω)
  let f (q : ℝ) := ∫ ω, M q ω ^ 2 ∂P
  obtain ⟨_, _, hU, _, _⟩ := average_derivative_properties (η := η) h2 hd hv hdl hlt hξ hΦ hK
  have hI := (memLp_observation (η := η) h1 hd hv hdl hlt hξ hp hK ht.le).integrable one_le_two
  have hH (q : ℝ) (hq : 0 ≤ q) : MemLp (H q) 2 P :=
    memLp_periodicFlow h1 hd hv hdl hlt hξ hp hq
  have hM (q : ℝ) (hq : q ∈ Icc 0 t) : MemLp (M q) 2 P :=
    memLp_lipschitz_height (hH q hq.1) (hU _ (sub_nonneg.2 hq.2))
  have hdiff (a b : ℝ) (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) (hab : a ≤ b) :
      0 ≤ f b - f a ∧ f b - f a ≤ (2 * K * lpNorm (H b - H a) 2 P) ^ 2 := by
    let A := Foundations.flowTimeSigma ξ 0 a
    let : MeasurableSpace Ω := mΩ
    let B (ω : Ω) := U (t - b) (H a ω)
    let R : Ω → ℝ := M b - B
    have hA : A ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
    have hce : P[M b | A] =ᵐ[P] M a :=
      average_martingale hd hv hdl hlt hξ hp hK.continuous ha.1 hab hb.2 hI
    have hRB : MemLp B 2 P := memLp_lipschitz_height (hH a ha.1) (hU _ (sub_nonneg.2 hb.2))
    have hR : MemLp R 2 P := (hM b hb).sub hRB
    obtain ⟨X, hX, he⟩ := ae_periodicFlow_past (η := η) hd hv hdl hlt hξ hp ha.1
    have hBm : AEStronglyMeasurable[A] B P :=
      (((hU _ (sub_nonneg.2 hb.2)).continuous.measurable.comp hX).stronglyMeasurable
        |>.aestronglyMeasurable).congr (he.mono fun _ hw => congrArg (U (t - b)) hw.symm)
    have hcenter := centered_normalized_error hA (hM b hb) hRB hBm
      (memLp_const (0 : ℝ) : MemLp (0 : Ω → ℝ) 2 P) hce
      (ae_of_all P fun ω => congrFun (condExp_zero (μ := P) (m := A)) ω) 1
    have hcenter' : M b - M a =ᵐ[P] R - P[R | A] := by
      have hR0 : M b - B - (fun _ : Ω => (0 : ℝ)) = R := sub_zero _
      have hM0 : M b - M a - (fun _ : Ω => (0 : ℝ)) = M b - M a := sub_zero _
      simpa only [one_smul, hR0, hM0] using hcenter
    have hbound : lpNorm R 2 P ≤ K * lpNorm (H b - H a) 2 P := by
      have hh := (hH b hb.1).sub (hH a ha.1)
      refine (lpNorm_mono_real (hh.norm.const_mul (K : ℝ)) (fun ω => ?_)).trans_eq ?_
      · exact (hU _ (sub_nonneg.2 hb.2)).norm_sub_le (H b ω) (H a ω)
      · change lpNorm ((K : ℝ) • fun ω => ‖(H b - H a) ω‖) 2 P = _
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg K.coe_nonneg, ← toReal_eLpNorm,
          eLpNorm_norm _ hh.aestronglyMeasurable, toReal_eLpNorm]
    have hn : lpNorm (M b - M a) 2 P ≤ 2 * K * lpNorm (H b - H a) 2 P := by
      rw [← toReal_eLpNorm, eLpNorm_congr_ae hcenter', toReal_eLpNorm, mul_assoc]
      exact (lpNorm_centered_le (m := A) hR).trans (mul_le_mul_of_nonneg_left hbound (by norm_num))
    change 0 ≤ f b - f a ∧ _
    have hvar : f b - f a = (lpNorm (M b - M a) 2 P) ^ 2 :=
      (integral_sq_sub_of_condExp hA (hM a ha) (hM b hb) hce).trans
        (lpNorm_two_sq ((hM b hb).sub (hM a ha))).symm
    rw [hvar]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ lpNorm_nonneg hn 2⟩
  show ContinuousOn f _
  intro r hr
  apply tendsto_iff_norm_sub_tendsto_zero.2
  by_cases hr0 : r = 0
  · subst r
    have hlim := tendsto_periodicFlow_zero (η := η) h1 hd hv hdl hlt hξ hp
    have hH0 : H 0 = fun _ => toPeriodic l h := by
      funext ω
      change toPeriodic l (flow η d v ξ 0 0 h ω) = _
      rw [Foundations.FlowProof.flow_diagonal]
    have hset : Icc (0 : ℝ) t = {0} ∪ Ioc 0 t := by
      ext q
      simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      constructor
      · rintro ⟨hq, hqt⟩
        exact hq.eq_or_lt.imp Eq.symm fun hh => ⟨hh, hqt⟩
      · rintro (rfl | ⟨hq, hqt⟩)
        · exact ⟨le_rfl, ht.le⟩
        · exact ⟨hq.le, hqt⟩
    rw [hset, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
    refine ⟨by simpa only [sub_self, norm_zero] using
      (tendsto_pure_nhds (fun q => ‖f q - f 0‖) (0 : ℝ)), ?_⟩
    have hlim' : Tendsto (fun q =>
        (2 * (K : ℝ) * lpNorm (H q - fun _ => toPeriodic l h) 2 P) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [H, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hlim.const_mul (2 * (K : ℝ))).pow 2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hlim'.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self))
    have hq : ∀ᶠ q in 𝓝[Ioc 0 t] (0 : ℝ), q ∈ Ioc 0 t := self_mem_nhdsWithin
    filter_upwards [hq] with q hq
    have hh := hdiff 0 q ⟨le_rfl, ht.le⟩ ⟨hq.1.le, hq.2⟩ hq.1.le
    rw [Real.norm_of_nonneg hh.1]
    simpa only [hH0] using hh.2
  · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    obtain ⟨C, B, hC, hB, hbound⟩ := periodicFlow_increment_bound (η := η)
      h1 hd hv hdl hlt hξ hp (half_pos hrp)
    let g (q : ℝ) := (2 * K * (‖q - r‖ * C + Real.sqrt ‖q - r‖ * B)) ^ 2
    have hg : Tendsto g (𝓝[Icc 0 t] r) (𝓝 0) := by
      have hgc : Continuous g := by
        dsimp only [g]
        fun_prop
      simpa only [g, sub_self, norm_zero, Real.sqrt_zero, zero_mul,
        add_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hgc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Icc 0 t))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
    have hq : ∀ᶠ q in 𝓝[Icc 0 t] r, q ∈ Icc 0 t := self_mem_nhdsWithin
    have hq' : ∀ᶠ q in 𝓝[Icc 0 t] r, r / 2 ≤ q :=
      eventually_nhdsWithin_of_eventually_nhds ((eventually_gt_nhds (half_lt_self hrp)).mono
        fun q he => he.le)
    filter_upwards [hq, hq'] with q hq hq'
    rcases le_total r q with hle | hle
    · obtain ⟨hn, hu⟩ := hdiff r q hr hq hle
      rw [Real.norm_of_nonneg hn]
      refine hu.trans ?_
      dsimp only [g]
      rw [Real.norm_of_nonneg (sub_nonneg.2 hle)]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) K.coe_nonneg) lpNorm_nonneg)
        (mul_le_mul_of_nonneg_left (hbound r q (half_le_self hrp.le) hle) (by positivity)) 2
    · obtain ⟨hn, hu⟩ := hdiff q r hq hr hle
      rw [norm_sub_rev, Real.norm_of_nonneg hn]
      refine hu.trans ?_
      dsimp only [g]
      rw [Real.norm_of_nonpos (sub_nonpos.2 hle), neg_sub]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) K.coe_nonneg) lpNorm_nonneg)
        (mul_le_mul_of_nonneg_left (hbound q r hq' hle) (by positivity)) 2

end KPZ.HelfferSjostrand.Energy
