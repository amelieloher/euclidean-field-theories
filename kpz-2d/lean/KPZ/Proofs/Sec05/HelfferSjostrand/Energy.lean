module

public import KPZ.Statements.Foundations.HeightDerivative
public import KPZ.Statements.Sec05.HelfferSjostrand
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Continuity
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Covariance
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Martingale
import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.RightDerivative
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction

/-!
# The Helffer–Sjöstrand energy identity

Equation (2.5), the last assertion of Proposition 5.1, expresses the conditional variance as
the integral of a right derivative. With `M_s = E[Φ(H_t) | noise on [0, s]] = U_{t-s}(H_s)`,
the variance is `E[M_t²] - E[M_0²]`. The map `s ↦ E[M_s²]` is continuous on `[0, t]` and has
right derivative `E|n_{t-s}(H_s)|²_w` on `(0, t)`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

omit [IsProbabilityMeasure P] in
private theorem measurable_clamped_flow (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (h : Height) :
    Measurable (fun p : ℝ × Ω => periodicFlow η d v ξ (max 0 p.1) h p.2) := by
  let T (s : ℝ) : Ici (0 : ℝ) := ⟨max 0 s, le_max_left _ _⟩
  have hT : Measurable T := (measurable_const.max measurable_id).subtype_mk
  let J (p : ℝ × Ω) := ((T p.1, h), p.2)
  have hJ : Measurable J :=
    ((hT.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have hm := (Foundations.jointTime η d v l hd hv hdl Ω ξ hξ.measurable_uncurry 0).2.2
  exact (Foundations.SemigroupDerivative.measurable_toPeriodic
      ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hlt).comp
    (hm.comp hJ)

private theorem measurable_clamped_eval
    (N : ℝ → PeriodicHeight l → PeriodicHeight l →L[ℝ] ℝ) {K : ℝ}
    (hN : ∀ q : ℝ, 0 ≤ q → ∀ g, ‖N q g‖ ≤ K)
    (hcont : ∀ a, ContinuousOn (fun p : ℝ × PeriodicHeight l => N p.1 p.2 a) (Ici 0 ×ˢ univ))
    (hcount : SecondCountableTopology (PeriodicHeight l)) :
    Measurable (fun p : (ℝ × PeriodicHeight l) × PeriodicHeight l =>
      N (max 0 p.1.1) p.1.2 p.2) := by
  let T (s : ℝ) : Ici (0 : ℝ) := ⟨max 0 s, le_max_left _ _⟩
  have hT : Continuous T := (continuous_const.max continuous_id).subtype_mk _
  let M (p : Ici (0 : ℝ) × PeriodicHeight l) := N p.1 p.2
  have hC (a : PeriodicHeight l) : Continuous (fun p => M p a) :=
    (hcont a).comp_continuous (continuous_subtype_val.prodMap continuous_id)
      (fun p => ⟨p.1.2, mem_univ _⟩)
  have hE := continuous_eval_family M (fun p => hN p.1 p.1.2 p.2) hC
  exact (hE.comp (((hT.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk
    continuous_snd)).measurable

private theorem average_energy_integrable
    (h1 : Foundations.SmoothStart.Stmt) (h2 : Foundations.SemigroupDerivative.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h : Height)
    {Φ : Height → ℝ} (hΦ : ContDiff ℝ 1 (onTorus l Φ))
    {K : ℝ≥0} (hK : LipschitzWith K (onTorus l Φ)) (t : ℝ) :
    Integrable (fun q : ℝ × Ω => dualEnergy η d v l
      (fieldDeriv η d v P ξ (t - q.1) Φ (flow η d v ξ 0 q.1 h q.2)))
      ((volume.restrict (Icc 0 t)).prod P) := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hcount := secondCountable_height hl hlt
  let H (p : ℝ × Ω) := periodicFlow η d v ξ (max 0 p.1) h p.2
  let N := averageDeriv η d v P ξ Φ
  let Z := stripNoise η d v ξ hl hlt 0 1
  let μ : Measure (ℝ × Ω) := (volume.restrict (Icc 0 t)).prod P
  obtain ⟨_, hN, _, hcont, _⟩ := average_derivative_properties (η := η) h2 hd hv hdl hlt hξ hΦ hK
  have hZ : MemLp Z 2 P := memLp_unit_stripNoise h1 hd hv hdl hlt hξ
  have hZm : Measurable Z :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise 0 1
  have hHm : Measurable H := measurable_clamped_flow hd hv hdl hlt hξ h
  let F (p : (ℝ × Ω) × Ω) := (N (max 0 (t - p.1.1)) (H p.1) (Z p.2)) ^ 2
  have hF : Measurable F :=
    ((measurable_clamped_eval N hN hcont hcount).comp
      (((measurable_fst.fst.const_sub t).prodMk (hHm.comp measurable_fst)).prodMk
        (hZm.comp measurable_snd))).pow_const _
  have hInt : Integrable F (μ.prod P) := by
    have hg : Integrable (fun ω => (K : ℝ) ^ 2 * ‖Z ω‖ ^ 2) P :=
      (((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ).const_mul _)
    refine (hg.comp_snd (μ := μ)).mono' hF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖(N (max 0 (t - p.1.1)) (H p.1) (Z p.2)) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    have hb : ‖N (max 0 (t - p.1.1)) (H p.1) (Z p.2)‖ ≤ (K : ℝ) * ‖Z p.2‖ :=
      ((N (max 0 (t - p.1.1)) (H p.1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hN _ (le_max_left _ _) _) (norm_nonneg _))
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  have he : ∀ᵐ p ∂μ, p.1 ∈ Icc (0 : ℝ) t :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => ae_of_all _ fun _ => hs)
  apply hInt.integral_prod_left.congr
  filter_upwards [he] with p hp
  have hC := stripNoise_unit_covariance (η := η) hd hv hdl hlt hξ
  have heq := integral_apply_height_sq hZ η d v hC (N (t - p.1) (H p))
  change (∫ ω, N (max 0 (t - p.1)) (H p) (Z ω) ^ 2 ∂P) = _
  rw [max_eq_right (sub_nonneg.2 hp.2)]
  rw [heq]
  simp only [N, H, periodicFlow, max_eq_right hp.1, averageDeriv, average, fieldDeriv]

private theorem secondMoment_endpoints
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    (Φ : Height → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hL : MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P) :
    let f (q : ℝ) := ∫ ω, (average η d v P ξ Φ (t - q) (periodicFlow η d v ξ q h ω)) ^ 2 ∂P
    condVariance η d v P ξ t Φ h = f t - f 0 := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let X (ω : Ω) := Φ (flow η d v ξ 0 t h ω)
  let M (q : ℝ) (ω : Ω) := average η d v P ξ Φ (t - q) (periodicFlow η d v ξ q h ω)
  have hMt : M t =ᵐ[P] X := by
    filter_upwards [(Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1]
      with ω hω
    simp only [M, X, sub_self, average, onTorus, Foundations.FlowProof.flow_diagonal,
      integral_const, probReal_univ, one_smul]
    exact PeriodicHeight.onTorus_toPeriodic hl hlt Φ (hω _ hp).1
  have hM0 (ω : Ω) : M 0 ω = ∫ z, X z ∂P := by
    simp only [M, sub_zero, periodicFlow, Foundations.FlowProof.flow_diagonal, average]
    exact PeriodicHeight.onTorus_toPeriodic hl hlt _ hp
  rw [condVariance, variance_eq_sub hL]
  change _ = (∫ ω, M t ω ^ 2 ∂P) - ∫ ω, M 0 ω ^ 2 ∂P
  rw [integral_congr_ae (hMt.mono fun ω he => congrArg (· ^ (2 : ℕ)) he)]
  simp only [hM0, integral_const, probReal_univ, one_smul, Pi.pow_apply, X]

end KPZ.HelfferSjostrand.Energy

namespace KPZ

open HelfferSjostrand.Energy

/-- The variance formula (2.5) of Proposition 5.1. -/
public theorem partEnergy_of (h1 : KPZ.Foundations.SmoothStart.Stmt)
    (h2 : KPZ.Foundations.SemigroupDerivative.Stmt) :
    KPZ.FieldAtFixedParameters.partEnergy.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ Φ hΦ hLip h hp t ht
  obtain ⟨K, hK⟩ := hLip
  let en (s : ℝ) (ω : Ω) :=
    dualEnergy η d v l (fieldDeriv η d v P ξ (t - s) Φ (flow η d v ξ 0 s h ω))
  let f (s : ℝ) := ∫ ω, (average η d v P ξ Φ (t - s) (periodicFlow η d v ξ s h ω)) ^ 2 ∂P
  let e (s : ℝ) := ∫ ω, en s ω ∂P
  have hL : MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P :=
    memLp_observation h1 hd hv hdl hlt hξ hp hK ht.le
  have hI : Integrable (fun p : ℝ × Ω => en p.1 p.2) ((volume.restrict (Icc 0 t)).prod P) :=
    average_energy_integrable h1 h2 hd hv hdl hlt hξ h hΦ hK t
  obtain ⟨hD, _, _, _, _⟩ := average_derivative_properties (η := η) h2 hd hv hdl hlt hξ hΦ hK
  refine ⟨hL, fun r hr g => (hD r hr.1 g).differentiableAt, hI, ?_⟩
  have hcont : ContinuousOn f (Icc 0 t) :=
    continuousOn_average_secondMoment h1 h2 hd hv hdl hlt hξ hp hΦ hK ht
  have hderiv (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivWithinAt f (e r) (Ioi r) r :=
    average_secondMoment_right h1 h2 hd hv hdl hlt hξ hp hΦ hK hr.1 hr.2
  have hFTC : ∫ s in (0 : ℝ)..t, e s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real ht.le hcont hderiv
      hI.integral_prod_left
  exact (secondMoment_endpoints hd hv hdl hlt hξ hp Φ ht.le hL).trans hFTC.symm

end KPZ
