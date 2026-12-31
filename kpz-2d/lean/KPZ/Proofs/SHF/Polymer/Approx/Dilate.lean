module

public import KPZ.Proofs.SHF.Polymer.Approx.One
public import KPZ.Proofs.SHF.Polymer.Construct.Dilate
import KPZ.Proofs.SHF.Units
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.Tsai.Law
import KPZ.Proofs.SHF.LimitPoints.SeqGap
import KPZ.Proofs.SHF.Polymer.CM1.LimitExists
import KPZ.Proofs.SHF.KernelLimit.All

/-!
# The polymer of a reference limit point at every smoothing time `b > 0`

Source: `paper-shf/sections/01-introduction.tex:277-280` (the polymer (e.polymer), for every `b > 0`,
`T > 2b`), `paper-shf/sections/07-polymer.tex:47-65` (proof of Theorem E(a), written for `b = 1`), with
Lemma 2.1 (`l.units`, `paper-shf/sections/02-setting.tex:47-53`; the window computation for
`R = √b` is `02-setting.tex:61`) and Lemma 2.2 (`l.scaling`, `02-setting.tex:82-92`).

Let `Z₀` be a reference limit point along `v_k → 0`, `b > 0` and `R = √b`. Then
`Z₀ = dilate R Z₁` with `Z₁ = dilate R⁻¹ Z₀`, and:
* by Lemma 2.1 (`units_partFlow`) the kernel flows with cutoff `refCutoff(v_k)/R`, strength `v_k`,
  on the same noises, have the laws of `dilate R⁻¹` of the reference kernel flows, so they converge
  in law to `Z₁` (`flowTendsto_unit`);
* these parameters lie in the two-sided window `𝔉_±(1 + |log R|/(2π))` once `v_k` is small
  (`twoSidedWindow_unit`);
* (CM1) for `Z₁` at the smoothing time `1` is (CM1) for `Z₀` at the smoothing time `b`
  (`gapIntegral_dilate`, `gapCauchy_partLimit`), and `K^{Z₁,1}_{0,T/b}(0,0) = b K^{Z₀,b}_{0,T}(0,0) > 0`
  (`scaling_partKernel`, `kernelLimit_partFunctions`).
So `Hyp` holds for `Z₁` along the shifted sequence, `Z₁` has a polymer at `(1, T/b)`
(`exists_isPolymerOf_one`), and its image under the dilation is a polymer of `Z₀` at `(b, T)`
(`PolymerConstruct.isPolymerOf_dilate`): `exists_isPolymerOf_ref`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.PolymerApprox

open PolymerConstruct

/-! ### Flows: dilation, shift, and the change of units -/

/-- Convergence in law of flows is preserved by dilations. -/
theorem flowTendsto_dilate {Ωk : ℕ → Type} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {Zk : ∀ k, Flow (Ωk k)}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}
    (h : FlowTendsto Pk Zk P Z) {a : ℝ} (ha : a ≠ 0) :
    FlowTendsto Pk (fun k => dilate a (Zk k)) P (dilate a Z) := by
  intro n j
  have key := (h n fun i => TsaiProof.dilateTest a ha (j i)).continuous_comp
    (continuous_const_smul (a ^ 2) : Continuous fun x : Fin n → ℝ => (a ^ 2) • x)
  have e1 : (fun k ω (i : Fin n) => flowPairings (dilate a (Zk k)) (j i) ω) =
      fun k => (fun x : Fin n → ℝ => (a ^ 2) • x) ∘
        fun ω (i : Fin n) => flowPairings (Zk k) (TsaiProof.dilateTest a ha (j i)) ω := by
    funext k ω i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    exact TsaiProof.flowPairings_dilate _ ha (j i) ω
  have e2 : (fun ω (i : Fin n) => flowPairings (dilate a Z) (j i) ω) =
      (fun x : Fin n → ℝ => (a ^ 2) • x) ∘
        fun ω (i : Fin n) => flowPairings Z (TsaiProof.dilateTest a ha (j i)) ω := by
    funext ω i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    exact TsaiProof.flowPairings_dilate _ ha (j i) ω
  change TendstoInDistribution (fun k ω (i : Fin n) => flowPairings (dilate a (Zk k)) (j i) ω)
    atTop (fun ω (i : Fin n) => flowPairings (dilate a Z) (j i) ω) Pk P
  rw [e1, e2]
  exact key

/-- Convergence in law of flows passes to the shifted sequence `k ↦ k + k₀`. -/
theorem flowTendsto_shift {Ωk : ℕ → Type} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {Zk : ∀ k, Flow (Ωk k)}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}
    (h : FlowTendsto Pk Zk P Z) (k₀ : ℕ) :
    FlowTendsto (fun k => Pk (k + k₀)) (fun k => Zk (k + k₀)) P Z := by
  intro n j
  have hj := h n j
  exact ⟨fun k => hj.forall_aemeasurable (k + k₀), hj.aemeasurable_limit,
    hj.tendsto.comp (tendsto_add_atTop_nat k₀)⟩

/-- A noise on a side `l` is a noise on every side equal to `l`, with the same kernels (a copy of
the private `LimitPointsProof.exists_noise_eq`). -/
theorem exists_noise_eqD {l l' : ℝ≥0∞} (h : l = l') {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsRegularWhiteNoise l ξ P) :
    ∃ ξ' : NoiseSpace l' → Ω → ℝ, IsRegularWhiteNoise l' ξ' P ∧
      ∀ (η : Mollifier) (d v : ℝ), kernelFlow η d v ξ' = kernelFlow η d v ξ := by
  subst h
  exact ⟨ξ, hξ, fun _ _ _ => rfl⟩

/-- **Lemma 2.1, read backwards**: the kernel flow with cutoff `ε/R` has the finite-dimensional laws
of `dilate R⁻¹` of the kernel flow with cutoff `ε`, on the same noise. -/
theorem sameFddLaw_unit (η : Mollifier) {ε v R : ℝ} (hε : 0 < ε) (hv : 0 < v) (hR : 0 < R)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) :
    SameFddLaw P (flowPairings (dilate R⁻¹ (kernelFlow η ε v ξ))) P
      (flowPairings (kernelFlow η (ε / R) v ξ)) := by
  obtain ⟨ξ', hξ', heq⟩ := exists_noise_eqD
    (ENNReal.top_div_of_ne_top (ENNReal.ofReal_ne_top (r := R))).symm ξ hξ
  have h := units_partFlow η ε v R hε hv hR ⊤ Ω Ω P P ξ ξ' hξ hξ'
  rw [heq] at h
  have hmk : ∀ (d : ℝ), 0 < d → ∀ (n : ℕ) (j : Fin n → FlowTest),
      AEMeasurable (fun ω (i : Fin n) => flowPairings (kernelFlow η d v ξ) (j i) ω) P :=
    fun d hd n j => AEMeasurable.of_eval fun i =>
      LimitPointsProof.aemeasurable_pairing hd hv.le hξ.toIsWhiteNoise (j i).2 _
  have h2 := TsaiProof.sameFddLaw_dilate h (hmk ε hε)
    (TsaiProof.aemeasurable_dilate (hmk (ε / R) (div_pos hε hR)) hR.ne')
    (inv_ne_zero hR.ne')
  rwa [dilate_dilate, inv_mul_cancel₀ hR.ne', dilate_one] at h2

/-- **The kernels with cutoff `refCutoff(v_k)/R` converge in law to `dilate R⁻¹ Z₀`.** -/
theorem flowTendsto_unit {η : Mollifier} {v : ℕ → ℝ} (hv : ∀ k, 0 < v k) {N : NoiseSequence}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (hflow : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    {R : ℝ} (hR : 0 < R) :
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k) / R) (v k) (N.ξ k)) P
      (dilate R⁻¹ Z₀) := by
  have hd := flowTendsto_dilate hflow (inv_ne_zero hR.ne')
  intro n j
  refine LimitPointsProof.tendstoInDistribution_of_map_eq (hd n j) (fun k =>
    AEMeasurable.of_eval fun i => LimitPointsProof.aemeasurable_pairing
      (div_pos (Real.exp_pos _) hR) (hv k).le (N.white k).toIsWhiteNoise (j i).2 _) fun k => ?_
  exact sameFddLaw_unit η (Real.exp_pos _) (hv k) hR (N.white k) n j

/-- The shifted noise sequence `k ↦ k + k₀`. -/
noncomputable def shiftSeq (N : NoiseSequence) (k₀ : ℕ) : NoiseSequence where
  Ω k := N.Ω (k + k₀)
  m k := N.m (k + k₀)
  P k := N.P (k + k₀)
  prob k := N.prob (k + k₀)
  ξ k := N.ξ (k + k₀)
  white k := N.white (k + k₀)

/-! ### The window -/

/-- For `v ≤ 2π/(|log R| + 1)`, `v ≤ 1`, the parameters `(refCutoff v / R, v)` lie in the
two-sided window `𝔉_±(1 + |log R|/(2π))`. -/
theorem twoSidedWindow_unit {R v : ℝ} (hR : 0 < R) (hv : 0 < v) (hv1 : v ≤ 1)
    (hvR : v ≤ 2 * Real.pi / (|Real.log R| + 1)) :
    TwoSidedWindow (1 + |Real.log R| / (2 * Real.pi)) (refCutoff v / R) v := by
  have hπ := Real.pi_pos
  have hc : 0 ≤ |Real.log R| / (2 * Real.pi) := by positivity
  refine ⟨div_pos (Real.exp_pos _) hR, ?_, hv, by linarith, ?_⟩
  · -- `refCutoff v ≤ R`
    rw [div_le_one hR, refCutoff, ← Real.exp_log hR]
    refine Real.exp_le_exp.2 ?_
    have h1 : |Real.log R| + 1 ≤ 2 * Real.pi / v := by
      rw [le_div_iff₀ hv]
      rw [le_div_iff₀ (by positivity)] at hvR
      linarith
    have h2 := neg_abs_le (Real.log R)
    have : -(2 * Real.pi / v) = -2 * Real.pi / v := by ring
    linarith
  · have hlog : Real.log (1 / (refCutoff v / R)) = Real.log R + 2 * Real.pi / v := by
      rw [one_div_div, refCutoff, Real.log_div hR.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog]
    have : 1 / v - (2 * Real.pi)⁻¹ * (Real.log R + 2 * Real.pi / v) =
        -(Real.log R / (2 * Real.pi)) := by
      field_simp
      ring
    rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith

/-! ### (CM1) and the kernel of the dilated limit point -/

theorem tendstoInMeasure_const_mul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (h : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω => c * f i ω) l (fun ω => c * g ω) := by
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  have := tendstoInMeasure_iff_dist.1 h (ε / c) (div_pos hε hc)
  refine this.congr fun i => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
  rw [div_le_iff₀ hc, mul_comm]

variable {η : Mollifier} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z₀ : Flow Ω}

/-- **(CM1) for `dilate R⁻¹ Z₀` at the smoothing time `1`**, from (CM1) for `Z₀` at `R²`. -/
theorem cm1_dilate (hZ₀ : IsRefLimitPoint η P Z₀) {R : ℝ} (hR : 0 < R) {T : ℝ}
    (q : FddTest 1 (T - 1)) : ∃ L : Ω → ℝ,
      TendstoInMeasure P (fun ς => gapIntegral (dilate R⁻¹ Z₀) 1 ς q.t q.ψ) (𝓝[>] 0) L := by
  set a := R⁻¹ with ha_def
  have ha : 0 < a := inv_pos.2 hR
  have ha2 : 0 < a ^ 2 := by positivity
  have hb : 0 < R ^ 2 := by positivity
  set t' : Fin (q.m + 2) → ℝ := fun i => R ^ 2 * q.t i with ht'
  have ht'm : StrictMono t' := fun i j hij => mul_lt_mul_of_pos_left (q.strictMono hij) hb
  set ψ' : (Fin (q.m + 2) → Plane) →ᵇ ℝ :=
    q.ψ.compContinuous ⟨fun y => a • y, continuous_const_smul _⟩ with hψ'
  obtain ⟨L₀, -, -, hL₀⟩ := gapCauchy_partLimit η Ω P Z₀ hZ₀ (R ^ 2) hb q.m t' ht'm ψ'
  refine ⟨fun ω => (a ^ 2)⁻¹ * L₀ ω, ?_⟩
  have hlim := tendstoInMeasure_const_mul (inv_pos.2 ha2) (hL₀.comp (tendsto_div_nhdsGT ha))
  refine hlim.congr' ?_ EventuallyEq.rfl
  have hev : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς ∧ ς < TheoremEProof.minGap q.t := by
    have h1 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), 0 < ς := self_mem_nhdsWithin
    have h2 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς < TheoremEProof.minGap q.t :=
      nhdsWithin_le_nhds (gt_mem_nhds (TheoremEProof.minGap_pos q.strictMono))
    filter_upwards [h1, h2] with ς a b
    exact ⟨a, b⟩
  filter_upwards [hev] with ς ⟨hς, hςg⟩
  refine Eventually.of_forall fun ω => ?_
  have hR2a : R ^ 2 * a ^ 2 = 1 := by
    rw [ha_def, inv_pow, mul_inv_cancel₀ hb.ne']
  have hlt : ∀ i : Fin (q.m + 1),
      (if i = 0 then t' 0 else t' i.castSucc + ς / a ^ 2) < t' i.succ := by
    intro i
    have hgi := TheoremEProof.minGap_le q.t i
    have hsi := q.strictMono (Fin.castSucc_lt_succ (i := i))
    have e : ς / a ^ 2 = R ^ 2 * ς := by
      field_simp
      rw [ha_def, inv_pow]
      field_simp
    split_ifs with hi
    · subst hi
      exact ht'm (Fin.succ_pos _)
    · simp only [ht', e]
      nlinarith
  have hd := gapIntegral_dilate hZ₀.1 ha (R ^ 2) t' hlt ψ' ω
  have e1 : a ^ 2 * R ^ 2 = 1 := by rw [mul_comm]; exact hR2a
  have e2 : (fun i => a ^ 2 * t' i) = q.t := by
    funext i
    simp only [ht', ← mul_assoc, e1, one_mul]
  have e3 : (fun x => ψ' (a⁻¹ • x)) = (⇑q.ψ : (Fin (q.m + 2) → Plane) → ℝ) := by
    funext x
    simp only [hψ', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [e1, e2, e3] at hd
  simp only [Function.comp_apply]
  rw [hd]

/-- **The kernel of `dilate R⁻¹ Z₀` is positive**: `K^{Z₁,1}_{0,T}(0,0) = R² K^{Z₀,R²}_{0,R²T}(0,0)`. -/
theorem kpos_dilate (hZ₀ : IsRefLimitPoint η P Z₀) {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 2 < T) :
    ∀ᵐ ω ∂P, 0 < (flowKernel (dilate R⁻¹ Z₀) 1 0 T 0 0 ω).toReal := by
  have hb : 0 < R ^ 2 := by positivity
  let q : SmoothingTriple := ⟨(R ^ 2 * 1, R ^ 2 * 0, R ^ 2 * T), by
    refine ⟨by positivity, ?_⟩
    simp only [mul_zero, mul_one, zero_add]
    nlinarith⟩
  filter_upwards [kernelLimit_partFunctions.1 η Ω P Z₀ hZ₀ q] with ω hω
  obtain ⟨hpos, hfin⟩ := hω.1 (R • 0) (R • 0)
  have hs := (scaling_partKernel Ω (dilate R⁻¹ Z₀) R 1 0 T 0 0 ω hR one_pos).1
  rw [dilate_dilate, mul_inv_cancel₀ hR.ne', dilate_one] at hs
  rw [hs]
  refine ENNReal.toReal_pos ?_ ?_
  · exact mul_ne_zero (ENNReal.ofReal_pos.2 hb).ne' hpos.ne'
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne

/-! ### The polymer of a reference limit point -/

/-- **The polymer of a reference limit point exists at every `b > 0`, `T > 2b`.** -/
public theorem exists_isPolymerOf_ref (hZ₀ : IsRefLimitPoint η P Z₀) (b T : ℝ)
    (h : b ≤ T - b) (hb : 0 < b) (hbT : 2 * b < T) :
    ∃ Pol : Ω → ProbabilityMeasure (PathOn b (T - b)), IsPolymerOf P Z₀ b T h Pol := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : ℝ, 0 < R ∧ b = R ^ 2 * 1 :=
    ⟨Real.sqrt b, Real.sqrt_pos.2 hb, by rw [mul_one, Real.sq_sqrt hb.le]⟩
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨T', rfl⟩ : ∃ T' : ℝ, T = R ^ 2 * T' := ⟨T / R ^ 2, by field_simp⟩
  have hT' : 2 < T' := by nlinarith
  have h' : (1 : ℝ) ≤ T' - 1 := by linarith
  obtain ⟨hrand, v, hv, hv0, N, hflow⟩ := hZ₀
  have hZ₀ : IsRefLimitPoint η P Z₀ := ⟨hrand, v, hv, hv0, N, hflow⟩
  -- the shift after which the parameters lie in the window
  have hc : 0 < min 1 (2 * Real.pi / (|Real.log R| + 1)) :=
    lt_min one_pos (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hv0.eventually (gt_mem_nhds hc))
  set C₀ := 1 + |Real.log R| / (2 * Real.pi) with hC₀
  have hC₀1 : 1 ≤ C₀ := by
    have : 0 ≤ |Real.log R| / (2 * Real.pi) := by positivity
    linarith
  set N' := shiftSeq N k₀ with hN'
  set v' : ℕ → ℝ := fun k => v (k + k₀) with hv'
  set d' : ℕ → ℝ := fun k => refCutoff (v' k) / R with hd'
  have hH : Hyp η C₀ N' d' v' P (dilate R⁻¹ Z₀) T' :=
    { one_le := hC₀1
      two_lt := hT'
      window := fun k => by
        have hk := hk₀ (k + k₀) (Nat.le_add_left _ _)
        exact twoSidedWindow_unit hR (hv _) (hk.le.trans (min_le_left _ _))
          (hk.le.trans (min_le_right _ _))
      random := LimitPointsProof.isRandomFlow_dilate hrand (inv_ne_zero hR.ne')
      flow := flowTendsto_shift (flowTendsto_unit hv hflow hR) k₀
      cm1 := cm1_dilate hZ₀ hR
      kpos := kpos_dilate hZ₀ hR hT' }
  obtain ⟨Pol₁, hPol₁⟩ := exists_isPolymerOf_one hH h'
  have hZ : Z₀ = dilate R (dilate R⁻¹ Z₀) := by
    rw [dilate_dilate, mul_inv_cancel₀ hR.ne', dilate_one]
  rw [hZ]
  exact ⟨_, isPolymerOf_dilate (LimitPointsProof.isRandomFlow_dilate hrand (inv_ne_zero hR.ne'))
    hR h' h hPol₁⟩

end KPZ.SHF.PolymerApprox
