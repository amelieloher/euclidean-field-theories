module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Noise
public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Drift
public import KPZ.Statements.Foundations.HeightDerivative
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Closed.FoundationsFlowWeak
import KPZ.Proofs.Foundations.Flow.Existence.Version
import KPZ.Proofs.Foundations.Flow.Primitive

/-!
# The positive-time increment of the height

For the flow of (2.2) from a periodic height and `0 < r ≤ a ≤ b`, the estimate `E‖H_b - H_a -
(W_b - W_a)‖² ≤ C (b - a)²` holds in `C(𝕋_l)`, with a constant uniform for `a, b` in a bounded
interval above `r`. The heights and the unit noise increment also have finite second moments.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Laplacian BoundedContinuousFunction KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

open Foundations.FlowExistence

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

private theorem laplacian_bound {f : Plane → ℝ} (x : Plane) :
    ‖Δ f x‖ ≤ 2 * ‖iteratedFDeriv ℝ 2 f x‖ := by
  let e : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun _ _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 2, ‖iteratedFDeriv ℝ 2 f x‖ := by
      apply Finset.sum_le_sum
      intro i _
      have h := (iteratedFDeriv ℝ 2 f x).le_opNorm ![e i, e i]
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        e.orthonormal.norm_eq_one, one_mul, mul_one] using h
    _ = _ := by simp

private theorem drift_sq_bound {c A B : ℝ} {f : Plane → ℝ} (x : Plane)
    (h1 : ‖iteratedFDeriv ℝ 1 f x‖ ≤ A) (h2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ B) :
    ‖kpzDrift c f x‖ ^ 2 ≤ 3 * (B ^ 2 + A ^ 4 + |c| ^ 2) := by
  have hLap := (laplacian_bound x (f := f)).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hgrad := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_iteratedFDeriv_one] at hgrad
  have hnorm : ‖kpzDrift c f x‖ ≤ B + A ^ 2 + |c| := by
    rw [kpzDrift, norm_div, show ‖(2 : ℝ)‖ = 2 by simp, div_le_iff₀ (by norm_num)]
    have hh : ‖‖fderiv ℝ f x‖ ^ 2‖ ≤ A ^ 2 := by
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine ((norm_sub_le (Δ f x + ‖fderiv ℝ f x‖ ^ 2) c).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hLap hh)) le_rfl)).trans ?_
    rw [Real.norm_eq_abs]
    linarith only [sq_nonneg A, abs_nonneg c]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (by nlinarith only [sq_nonneg (B - A ^ 2), sq_nonneg (B - |c|), sq_nonneg (A ^ 2 - |c|)])

private theorem enorm_le_jet {g : Height}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : ℕ) (x : Plane) (hfin : jetSup j g < ⊤) :
    ‖iteratedFDeriv ℝ j g x‖ ≤ (jetSup j g).toReal := by
  have h := ENNReal.toReal_mono hfin.ne (enorm_spatialJet_le j g x)
  rwa [spatialJet_apply j hg, toReal_enorm] at h

/-- Uniform second moment of the drift of (2.2) on every positive-time interval. -/
private theorem lintegral_drift_sq_bound [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    (U : InteriorFlow (l := l) P (fun q ω => flow η d v ξ 0 q h ω) 0)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ q ≥ r,
      ∫⁻ ω, ‖toPeriodic l (kpzDrift c (U.height (q, ω)))‖ₑ ^ 2 ∂P ≤ C := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C₁, hC₁⟩ := jetSup_moment_on Foundations.flowSmoothing Foundations.flowBasic
    hd hv hdl hlt hξ (ae_of_all _ fun _ => hp) U hr (j := 1) le_rfl 4
  obtain ⟨C₂, hC₂⟩ := jetSup_moment_on Foundations.flowSmoothing Foundations.flowBasic
    hd hv hdl hlt hξ (ae_of_all _ fun _ => hp) U hr (j := 2) (by decide) 2
  refine ⟨3 * (ENNReal.ofReal C₂ + ENNReal.ofReal C₁ + ENNReal.ofReal (|c| ^ 2)),
    by finiteness, fun q hq => ?_⟩
  let B (ω : Ω) := jetSup 2 (U.height (q, ω))
  let A (ω : Ω) := jetSup 1 (U.height (q, ω))
  have hAm : Measurable A := (measurable_jetSup _).comp
    (U.measurable_height.comp (measurable_const.prodMk measurable_id))
  have hBm : Measurable B := (measurable_jetSup _).comp
    (U.measurable_height.comp (measurable_const.prodMk measurable_id))
  have hA : ∀ᵐ ω ∂P, A ω < ⊤ := by
    filter_upwards [ae_lt_top (hAm.pow_const 4) ((hC₁ q hq).trans_lt ENNReal.ofReal_lt_top).ne]
      with ω hω
    exact lt_top_iff_ne_top.mpr (fun he => by simp [he] at hω)
  have hB : ∀ᵐ ω ∂P, B ω < ⊤ := by
    filter_upwards [ae_lt_top (hBm.pow_const 2) ((hC₂ q hq).trans_lt ENNReal.ofReal_lt_top).ne]
      with ω hω
    exact lt_top_iff_ne_top.mpr (fun he => by simp [he] at hω)
  have hdle : ∀ᵐ ω ∂P, ‖toPeriodic l (kpzDrift c (U.height (q, ω)))‖ₑ ^ 2 ≤
      3 * (B ω ^ 2 + A ω ^ 4 + ENNReal.ofReal (|c| ^ 2)) := by
    filter_upwards [hA, hB] with ω ha hb
    let f := U.height (q, ω)
    let M := 3 * ((B ω).toReal ^ 2 + (A ω).toReal ^ 4 + |c| ^ 2)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hg : ‖toPeriodic l (kpzDrift c f)‖ ≤ Real.sqrt M := by
      apply (PeriodicHeight.norm_le_iff (Real.sqrt_nonneg _)).2
      intro x
      rw [PeriodicHeight.toPeriodic_apply hl hlt (kpzDrift_smooth c (U.smooth _)).continuous
        (kpzDrift_periodic c (U.periodic _))]
      apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
      rw [← sq, ← sq, Real.sq_sqrt hM, ← Real.norm_eq_abs]
      exact drift_sq_bound x
        (enorm_le_jet (U.smooth _) 1 x ha) (enorm_le_jet (U.smooth _) 2 x hb)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hg 2)).trans_eq ?_
    rw [Real.sq_sqrt hM]
    dsimp only [M]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_add (by positivity) (sq_nonneg _),
      ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha.ne, ENNReal.ofReal_toReal hb.ne]
    norm_num
  apply (lintegral_mono_ae hdle).trans
  have hBA : Measurable (fun ω => B ω ^ 2 + A ω ^ 4) :=
    (hBm.pow_const _).add (hAm.pow_const _)
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hBA,
    lintegral_add_left (hBm.pow_const 2), lintegral_const, measure_univ, mul_one]
  gcongr
  · exact hC₂ q hq
  · exact hC₁ q hq

/-- The drift in (2.2) contributes an increment whose second moment is bounded by the square
of the time step uniformly above any fixed positive time. -/
public theorem flow_drift_increment_sq [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {r : ℝ} (hr : 0 < r) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a b : ℝ, r ≤ a → a ≤ b →
      ∫⁻ ω, ‖toPeriodic l (flow η d v ξ 0 b h ω) -
        toPeriodic l (flow η d v ξ 0 a h ω) - stripNoise η d v ξ hl hlt a b ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (b - a) ^ 2 * C := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have := secondCountable_height hl hlt
  obtain ⟨W, hWm, _, hW, hWr⟩ := Foundations.noisePrimitive η d v l hd hv hdl hlt Ω P ξ hξ
  have hind : Indep (MeasurableSpace.comap (fun _ : Ω => h) inferInstance)
      (noiseSigma ξ (Ici 0 ×ˢ univ)) P := by
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  obtain ⟨Y⟩ := exists_positiveSolution Foundations.flowWeak Foundations.flowSmoothing
    Foundations.flowBasic hd hv hdl hlt hξ measurable_const (ae_of_all _ fun _ => hp) hind
    W hWm hW hWr
  let U : InteriorFlow (l := l) P (fun q ω => flow η d v ξ 0 q h ω) 0 :=
    ⟨Y.height, Y.measurable_height, Y.smooth, Y.periodic, Y.ae_eq⟩
  let c := pairPotential η d v 0
  let D (p : ℝ × Ω) := toPeriodic l (kpzDrift c (U.height p))
  have hD : Measurable D := (Foundations.SemigroupDerivative.measurable_toPeriodic hl hlt).comp
    (measurable_kpzDrift U.measurable_height U.smooth c)
  obtain ⟨C, hC, hCb⟩ := lintegral_drift_sq_bound hd hv hdl hlt hξ hp U c hr
  refine ⟨C, hC, fun a b ha hab => ?_⟩
  have hb : ∀ q ∈ Icc a b, ∫⁻ ω, ‖D (q, ω)‖ₑ ^ 2 ∂P ≤ C :=
    fun q hq => hCb q (ha.trans hq.1)
  have hInt : ∀ᵐ ω ∂P, IntervalIntegrable (fun q => D (q, ω)) volume a b := by
    let μ : Measure ℝ := volume.restrict (Ioc a b)
    have hm : Measurable (fun z : ℝ × Ω => ‖D z‖ₑ ^ 2) := hD.enorm.pow_const _
    have hfin : ∫⁻ z, ‖D z‖ₑ ^ 2 ∂(μ.prod P) < ⊤ := by
      rw [lintegral_prod _ hm.aemeasurable]
      refine (lintegral_mono_ae (g := fun _ => C) ?_).trans_lt ?_
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun q hq => hb q ⟨hq.1.le, hq.2⟩
      · rw [lintegral_const]
        exact ENNReal.mul_lt_top hC (measure_lt_top μ _)
    rw [lintegral_prod_symm _ hm.aemeasurable] at hfin
    filter_upwards [ae_lt_top (hm.lintegral_prod_left') hfin.ne] with ω hω
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmω := hD.comp (measurable_id.prodMk (measurable_const (a := ω)))
    exact (memLp_two_of_lintegral_enorm_sq hmω.aestronglyMeasurable hω).integrable one_le_two
  have he : (fun ω => toPeriodic l (flow η d v ξ 0 b h ω) -
      toPeriodic l (flow η d v ξ 0 a h ω) - stripNoise η d v ξ hl hlt a b ω) =ᵐ[P]
      fun ω => ∫ q in a..b, D (q, ω) := by
    filter_upwards [Y.ae_eq a (hr.trans_le ha), Y.ae_eq b (hr.trans_le (ha.trans hab)),
      Y.equation, hW a b hab, ae_stripNoise_apply hd hv hdl hlt hξ hab, hInt]
      with ω haω hbω heq hnoise hstrip hI
    rw [← haω, ← hbω]
    apply PeriodicHeight.ext
    intro x
    change (toPeriodic l (Y.height (b, ω))).1 x - (toPeriodic l (Y.height (a, ω))).1 x -
      (stripNoise η d v ξ hl hlt a b ω).1 x = PeriodicHeight.evalCLM x (∫ q in a..b, D (q, ω))
    rw [PeriodicHeight.toPeriodic_apply hl hlt (Y.height _).continuous (Y.periodic _),
      PeriodicHeight.toPeriodic_apply hl hlt (Y.height _).continuous (Y.periodic _), hstrip,
      ← (PeriodicHeight.evalCLM x).intervalIntegral_comp_comm hI]
    simp only [PeriodicHeight.evalCLM_apply, D]
    have hev (q : ℝ) : (toPeriodic l (kpzDrift c (U.height (q, ω)))).1 x =
        kpzDrift c (Y.height (q, ω)) x :=
      PeriodicHeight.toPeriodic_apply hl hlt (kpzDrift_smooth c (U.smooth _)).continuous
        (kpzDrift_periodic c (U.periodic _)) _
    simp_rw [hev]
    linarith only [heq a b (hr.trans_le ha) (hr.trans_le (ha.trans hab)) x, hnoise x]
  rw [lintegral_congr_ae (he.mono fun _ hw => congrArg (fun z : PeriodicHeight l => ‖z‖ₑ ^ 2) hw)]
  exact lintegral_integrated_drift_sq_le hD hab hC hb

/-- The periodic height in (2.5), expressed as an element of the supremum norm space. -/
@[expose] public noncomputable def periodicFlow (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (q : ℝ) (h : Height) (ω : Ω) : PeriodicHeight l :=
  toPeriodic l (flow η d v ξ 0 q h ω)

/-- The periodic flow is measurable at each nonnegative time. -/
public theorem measurable_periodicFlow [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h : Height) {q : ℝ} (hq : 0 ≤ q) :
    Measurable (periodicFlow η d v ξ q h) := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hb : Measurable (fun p : Height × Ω => flow η d v ξ 0 q p.1 p.2) :=
    (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 q hq).1
  change Measurable ((fun h' : Height => toPeriodic l h') ∘
    (fun p : Height × Ω => flow η d v ξ 0 q p.1 p.2) ∘ (fun ω : Ω => (h, ω)))
  exact (Foundations.SemigroupDerivative.measurable_toPeriodic hl hlt).comp
    (hb.comp ((measurable_const (a := h)).prodMk measurable_id))

/-- The supremum norm agrees with the pointwise supremum for a periodic height. -/
public theorem enorm_height_eq_iSup {g : Height} (hl : 0 < l) (hlt : l < ⊤)
    (hg : IsPeriodic l g) :
    ‖toPeriodic l g‖ₑ = ⨆ x, ‖g x‖ₑ := by
  change ‖(toPeriodic l g).1‖ₑ = _
  rw [BoundedContinuousFunction.enorm_eq_iSup_enorm]
  simp_rw [PeriodicHeight.toPeriodic_apply hl hlt g.continuous hg]

/-- At every nonnegative time, the periodic flow in (2.5) has a second moment. -/
public theorem memLp_periodicFlow [IsProbabilityMeasure P] (h1 : Foundations.SmoothStart.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {q : ℝ} (hq : 0 ≤ q) :
    MemLp (periodicFlow η d v ξ q h) 2 P := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have := secondCountable_height hl hlt
  apply memLp_two_of_lintegral_enorm_sq
    (measurable_periodicFlow hd hv hdl hlt hξ h hq).aestronglyMeasurable
  have hper := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 q hq).2.2.1
  have he : (fun ω => ‖periodicFlow η d v ξ q h ω‖ₑ ^ 2) =ᵐ[P]
      fun ω => (⨆ x, ‖flow η d v ξ 0 q h ω x‖ₑ) ^ 2 := by
    filter_upwards [hper] with ω hω
    exact congrArg (· ^ (2 : ℕ)) (enorm_height_eq_iSup hl hlt (hω h hp).1)
  obtain ⟨C, hC⟩ := (h1 η d v l hd hv hdl hlt Ω P ξ hξ h hp 2).2.1 q
  exact (lintegral_congr_ae he).trans_lt ((hC q ⟨hq, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top)

/-- The unit noise increment has a finite second moment in the periodic supremum norm. -/
public theorem memLp_unit_stripNoise [IsProbabilityMeasure P] (h1 : Foundations.SmoothStart.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    MemLp (stripNoise η d v ξ hl hlt 0 1) 2 P := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have := secondCountable_height hl hlt
  let h : Height := 0
  have hp : IsPeriodic l h := fun _ _ _ => rfl
  let G (q : ℝ) := periodicFlow η d v ξ q h
  have hG₁ : MemLp (G 1) 2 P := memLp_periodicFlow h1 hd hv hdl hlt hξ hp zero_le_one
  have hG₂ : MemLp (G 2) 2 P := memLp_periodicFlow h1 hd hv hdl hlt hξ hp (by norm_num)
  let W := stripNoise η d v ξ hl hlt 1 2
  have hm (r t : ℝ) : Measurable (stripNoise η d v ξ hl hlt r t) :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise r t
  obtain ⟨C, hC, hCb⟩ := flow_drift_increment_sq hd hv hdl hlt hξ hp zero_lt_one
  let R (ω : Ω) := G 2 ω - G 1 ω - W ω
  have hR : MemLp R 2 P :=
    memLp_two_of_lintegral_enorm_sq
      ((hG₂.aestronglyMeasurable.sub hG₁.aestronglyMeasurable).sub
        (hm 1 2).aestronglyMeasurable)
      ((hCb 1 2 le_rfl (by norm_num)).trans_lt (ENNReal.mul_lt_top (by finiteness) hC))
  have hW : MemLp W 2 P := by
    refine MemLp.ae_eq (ae_of_all _ fun ω => ?_) ((hG₂.sub hG₁).sub hR)
    change G 2 ω - G 1 ω - (G 2 ω - G 1 ω - W ω) = W ω
    abel
  have hLaw := normalized_stripNoise_law (η := η) hd hv hdl hlt hξ (s := 1) (u := 2) (by norm_num)
  have he : P.map W = P.map (stripNoise η d v ξ hl hlt 0 1) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, inv_one, one_smul] using hLaw
  apply (memLp_map_measure_iff (measurable_id.aestronglyMeasurable)
    (hm 0 1).aemeasurable).1
  rw [← he]
  exact (memLp_map_measure_iff (measurable_id.aestronglyMeasurable)
    (hm 1 2).aemeasurable).2 hW

end KPZ.HelfferSjostrand.Energy
