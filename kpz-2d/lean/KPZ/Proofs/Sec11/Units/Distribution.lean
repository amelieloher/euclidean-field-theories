module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Probability-law arguments on varying prelimit spaces for Proposition 11.3. -/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Units

section

variable {E Ω' : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {X Y : ∀ n, Ω n → E} {Z : Ω' → E}

theorem distribution_eventually_congr (h : TendstoInDistribution X atTop Z P Q)
    (hy : ∀ n, AEMeasurable (Y n) (P n)) (he : ∀ᶠ n in atTop, X n =ᵐ[P n] Y n) :
    TendstoInDistribution Y atTop Z P Q := by
  refine ⟨hy, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  filter_upwards [he] with n hn
  exact Subtype.ext (Measure.map_congr hn)

theorem distribution_with_parameter [SecondCountableTopology E] [PseudoMetrizableSpace E]
    {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] [PseudoMetrizableSpace D]
    (h : TendstoInDistribution X atTop Z P Q) {a : ℕ → D} {b : D}
    (hab : Tendsto a atTop (𝓝 b)) :
    TendstoInDistribution (fun n ω => (X n ω, a n)) atTop (fun ω => (Z ω, b)) P Q := by
  have hx := h.forall_aemeasurable
  have hz := h.aemeasurable_limit
  refine ⟨fun n => (hx n).prodMk aemeasurable_const, hz.prodMk aemeasurable_const, ?_⟩
  have hh := ProbabilityMeasure.continuous_prod.tendsto _ |>.comp
    (h.tendsto.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hab))
  have hlaw {W : Type} [MeasurableSpace W] (M : Measure W) [IsProbabilityMeasure M]
      (U : W → E) (hU : AEMeasurable U M) (d : D) :
      (⟨M.map (fun ω => (U ω, d)), inferInstance⟩ :
        ProbabilityMeasure (E × D)) = ProbabilityMeasure.prod (⟨M.map U, inferInstance⟩ : ProbabilityMeasure E)
          (diracProba d) := by
    apply Subtype.ext
    change M.map (fun ω => (U ω, d)) = (M.map U).prod (Measure.dirac d)
    rw [Measure.prod_dirac]
    exact (AEMeasurable.map_map_of_aemeasurable
      (show Measurable (fun x : E => (x, d)) from measurable_id.prodMk measurable_const).aemeasurable
      hU).symm
  simp only [Function.comp_def] at hh
  rw [← hlaw Q Z hz b] at hh
  exact hh.congr' (Eventually.of_forall fun n => (hlaw (P n) (X n) (hx n) (a n)).symm)

theorem distribution_lintegral_bound [HasOuterApproxClosed E]
    (h : TendstoInDistribution X atTop Z P Q) {f : E → ℝ} (hf : Continuous f) (hf₀ : 0 ≤ f)
    {C : ℝ≥0∞} (hC : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (f (X n ω)) ∂P n ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (f (Z ω)) ∂Q ≤ C := by
  have hf' := hf.measurable.ennreal_ofReal
  have hd := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := Q.map Z) (μs := fun n => (P n).map (X n)) hf hf₀
    (fun _ hs => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hs)
  simp_rw [lintegral_map' hf'.aemeasurable (h.forall_aemeasurable _)] at hd
  rw [lintegral_map' hf'.aemeasurable h.aemeasurable_limit] at hd
  exact hd.trans (liminf_le_of_frequently_le' hC.frequently)

theorem distribution_closed_lower [HasOuterApproxClosed E]
    (h : TendstoInDistribution X atTop Z P Q) {F : Set E} (hF : IsClosed F)
    {c : ℝ≥0∞} (hc : ∀ᶠ n in atTop, c ≤ P n (X n ⁻¹' F)) :
    c ≤ Q (Z ⁻¹' F) := by
  have hd := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  change (limsup (fun n => (P n).map (X n) F) atTop) ≤ Q.map Z F at hd
  simp_rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hF.measurableSet] at hd
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF.measurableSet] at hd
  exact (le_limsup_of_frequently_le' hc.frequently).trans hd

end

/-- Asymptotically close couplings transfer weak convergence even on varying spaces. -/
theorem distribution_of_close_couplings {Ω Ω' : ℕ → Type} {W : Type}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)] [MeasurableSpace W]
    {P : ∀ n, Measure (Ω n)} {P' : ∀ n, Measure (Ω' n)} {Q : Measure W}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)] [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → ℝ} {Y : ∀ n, Ω' n → ℝ} {Z : W → ℝ}
    (hX : TendstoInDistribution X atTop Z P Q) (hY : ∀ n, AEMeasurable (Y n) (P' n))
    (hclose : ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∀ᶠ n in atTop,
      ∃ (V : Type) (_mV : MeasurableSpace V) (M : Measure V) (_ : IsProbabilityMeasure M)
        (U V' : V → ℝ), IdentDistrib (X n) U (P n) M ∧ IdentDistrib (Y n) V' (P' n) M ∧
        M {ω | ε < |U ω - V' ω|} ≤ ENNReal.ofReal κ) :
    TendstoInDistribution Y atTop Z P' Q := by
  refine ⟨hY, hX.aemeasurable_limit, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hbounded hlip
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨L, hL⟩ := hlip
  have hC₀ : 0 ≤ C := by simpa only [dist_self] using hC 0 0
  have hf := hL.continuous.measurable
  change Tendsto (fun n => ∫ x, f x ∂((P' n).map (Y n))) atTop
    (𝓝 (∫ x, f x ∂(Q.map Z)))
  simp_rw [integral_map (hY _) hf.aestronglyMeasurable,
    integral_map hX.aemeasurable_limit hf.aestronglyMeasurable]
  have ht := tendsto_iff_forall_lipschitz_integral_tendsto.mp hX.tendsto f ⟨C, hC⟩ ⟨L, hL⟩
  change Tendsto (fun n => ∫ x, f x ∂((P n).map (X n))) atTop
    (𝓝 (∫ x, f x ∂(Q.map Z))) at ht
  simp_rw [integral_map (hX.forall_aemeasurable _) hf.aestronglyMeasurable,
    integral_map hX.aemeasurable_limit hf.aestronglyMeasurable] at ht
  apply Metric.tendsto_nhds.2
  intro e he
  let ε := e / (4 * ((L : ℝ) + 1))
  let κ := e / (4 * (C + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  filter_upwards [hclose ε κ hε hκ, Metric.tendsto_nhds.1 ht (e / 2) (by positivity)]
    with n hn hnt
  obtain ⟨V, mV, M, hM, U, V', hU, hV, hbad⟩ := hn
  let : MeasurableSpace V := mV
  let : IsProbabilityMeasure M := hM
  have h_int (G : V → ℝ) (hG : AEMeasurable G M) : Integrable (fun ω => f (G ω)) M := by
    refine Integrable.of_bound (hf.comp_aemeasurable hG).aestronglyMeasurable (|f 0| + C)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hh := (abs_sub_abs_le_abs_sub (f (G ω)) (f 0)).trans
      (by simpa only [Real.dist_eq] using hC (G ω) 0)
    linarith only [hh]
  have hU' := h_int U hU.aemeasurable_snd
  have hV' := h_int V' hV.aemeasurable_snd
  let B : Set V := {ω | ε < |U ω - V' ω|}
  have hBm : NullMeasurableSet B M := nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable (hU.aemeasurable_snd.sub hV.aemeasurable_snd))
  have hcomp (ω : V) (hω : ω ∈ Bᶜ) : ‖f (U ω) - f (V' ω)‖ ≤ (L : ℝ) * ε := by
    apply hL.norm_sub_le_of_le
    exact le_of_not_gt hω
  have hnorm : Integrable (fun ω => ‖f (U ω) - f (V' ω)‖) M := (hU'.sub hV').norm
  have hi : dist (∫ ω, f (U ω) ∂M) (∫ ω, f (V' ω) ∂M) ≤
      (L : ℝ) * ε + C * M.real B := by
    rw [dist_eq_norm, ← integral_sub hU' hV']
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_add_compl₀ hBm.compl hnorm, compl_compl]
    have ha := setIntegral_mono_on₀ hnorm.integrableOn
      (integrableOn_const (μ := M) (s := Bᶜ) (C := (L : ℝ) * ε)) hBm.compl hcomp
    have hb := setIntegral_mono hnorm.integrableOn
      (integrableOn_const (μ := M) (s := B) (C := C)) fun ω => by
        simpa only [dist_eq_norm] using hC (U ω) (V' ω)
    simp only [setIntegral_const, smul_eq_mul] at ha hb
    have hmass : M.real Bᶜ ≤ 1 := by
      exact (measureReal_mono (subset_univ Bᶜ)).trans_eq probReal_univ
    exact add_le_add (ha.trans ((mul_le_mul_of_nonneg_right hmass (by positivity)).trans_eq
      (one_mul _))) (hb.trans_eq (mul_comm _ _))
  have hUeq := (hU.comp hf).integral_eq
  have hVeq := (hV.comp hf).integral_eq
  have hκ' : M.real B ≤ κ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hκ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  have hquarter (x : ℝ) (hx : 0 ≤ x) : x * (e / (4 * (x + 1))) ≤ e / 4 := by
    have hp : 0 < 4 * (x + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_right (show x ≤ x + 1 by linarith) he.le]
  have hLε : (L : ℝ) * ε ≤ e / 4 := hquarter L L.coe_nonneg
  have hCκ : C * κ ≤ e / 4 := hquarter C hC₀
  have hdiff : dist (∫ ω, f (Y n ω) ∂P' n) (∫ ω, f (X n ω) ∂P n) ≤ e / 2 := by
    rw [dist_comm, show (∫ ω, f (X n ω) ∂P n) = _ from hUeq,
      show (∫ ω, f (Y n ω) ∂P' n) = _ from hVeq]
    exact hi.trans (by linarith only [hLε, hCκ, mul_le_mul_of_nonneg_left hκ' hC₀])
  exact (dist_triangle _ _ _).trans_lt (by linarith only [hdiff, hnt])

end KPZ.Units
