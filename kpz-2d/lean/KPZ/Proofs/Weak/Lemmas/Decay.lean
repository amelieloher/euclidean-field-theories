module

public import KPZ.Statements.Weak.Lemmas.Decay
import KPZ.Proofs.Closed.BoundedCovarianceDecay
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Paper 1, Lemmas A.1 and A.2

A.1 is `KPZ.boundedCovarianceDecay` with `C₀ = 1`: the weak range lies in the window `𝔉(1)`
(`KPZ.Foundations.weakCouplingCoordinate`). A.2: the flow is the logarithm of the Feynman–Kac
integral at each point almost surely (`KPZ.Foundations.flowBasic`), and that integral is positive
and, almost surely, finite: its mean is `∫ p_{t-s} = 1`, since each bridge mass has mean one
(`KPZ.Foundations.massMeanOne` for a Dirac endpoint law).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Weak

/-- **Lemma A.1 of paper 1** (`KPZ.Weak.DecayOfCovariance.Stmt`). -/
public theorem decayOfCovariance : DecayOfCovariance.Stmt := by
  intro η
  obtain ⟨u₀, hu₀, -, _, -, -, -, hWin, -⟩ := Foundations.weakCouplingCoordinate η
  refine ⟨u₀, hu₀, fun p => ?_⟩
  obtain ⟨C, hC, hdecay⟩ :=
    boundedCovarianceDecay η 1 (max p 1) le_rfl (lt_max_of_lt_right one_pos)
  refine ⟨C, hC, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ d v hw μ hμ t ht y
  have hwin : Window 1 d v := (hWin d v hw).2.2.1
  have h := (hdecay l hl hlt Ω P ξ hξ d v hwin hw.d_le_one μ hμ t ht y).2.2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right Metric.infDist_nonneg)
    (neg_le_neg (le_max_left _ _))

/-- **Lemma A.2 of paper 1** (`KPZ.Weak.FeynmanKac.Stmt`). -/
public theorem feynmanKac : FeynmanKac.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s t hst y
  have hl : 0 < l := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hd) hdl
  have hts : 0 < t - s := sub_pos.mpr hst
  obtain ⟨-, -, -, hev, -, -⟩ := Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le
  let J := Set.Icc s t ∩ Set.Icc s t
  let B : Plane → Ω → ℝ≥0∞ := fun a ω =>
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) ∂bridge s t a y
  let K : Plane → Ω → ℝ≥0∞ := fun a ω => transitionKernel η d v ξ (Set.Icc s t) s t a y ω
  -- measurability
  have hBm : Measurable fun q : Plane × Ω => B q.1 q.2 := by
    have h := (Foundations.Measurability.measurable_inner η hd hv hl hξ.measurable_uncurry
      (I := Set.Icc s t) measurableSet_Icc s t (G := fun _ => 1) measurable_const).comp
      (f := fun q : Plane × Ω => ((q.1, y), q.2)) (by fun_prop)
    simpa only [Function.comp_def, one_mul] using h
  have hheat : Measurable fun a : Plane => ENNReal.ofReal (heatKernel (t - s) (y - a)) := by
    unfold heatKernel
    fun_prop
  have hKm : Measurable fun q : Plane × Ω => K q.1 q.2 :=
    (hheat.comp measurable_fst).mul hBm
  -- each bridge mass is positive and has mean one
  have hmass (a : Plane) :
      (∀ ω, 0 < B a ω) ∧ ∫⁻ ω, B a ω ∂P = 1 := by
    obtain ⟨h1, h2⟩ := Foundations.massMeanOne η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise
      (Set.Icc s t) measurableSet_Icc s t hst (Measure.dirac (a, y)) inferInstance
    have he (ω : Ω) : mass η d v ξ (Set.Icc s t) s t (ProbabilityTheory.Kernel.const Ω
        (Measure.dirac (a, y))) ω = B a ω := by
      simp only [mass, ProbabilityTheory.Kernel.const_apply]
      rw [lintegral_dirac]
    simp only [he] at h1 h2
    exact ⟨h1, h2⟩
  -- the mean of the kernel integral is one, so it is finite almost surely
  have hmean : ∫⁻ ω, (∫⁻ a, K a ω) ∂P = 1 := by
    have hsw : AEMeasurable (Function.uncurry fun (ω : Ω) (a : Plane) => K a ω) (P.prod volume) :=
      (hKm.comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hsw]
    have hx (a : Plane) : ∫⁻ ω, K a ω ∂P = ENNReal.ofReal (heatKernel (t - s) (y - a)) := by
      change ∫⁻ ω, ENNReal.ofReal (heatKernel (t - s) (y - a)) * B a ω ∂P = _
      have hBa : Measurable fun ω => B a ω := hBm.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hBa, (hmass a).2, mul_one]
    simp_rw [hx]
    exact lintegral_heatKernel_sub_left hts y
  have hIm : Measurable fun ω => ∫⁻ a, K a ω :=
    (hKm.comp measurable_swap).lintegral_prod_right'
  have hfin : ∀ᵐ ω ∂P, ∫⁻ a, K a ω < ⊤ := ae_lt_top hIm (by rw [hmean]; exact ENNReal.one_ne_top)
  filter_upwards [hev y, hfin] with ω hω hf h hh
  let I := ∫⁻ a, K a ω * ENNReal.ofReal (Real.exp (h a))
  obtain ⟨M, hM⟩ := Foundations.Tools.bounded_of_periodic hl hlt hh
  have hIfin : I < ⊤ := by
    have hle : I ≤ (∫⁻ a, K a ω) * ENNReal.ofReal (Real.exp M) := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun a => mul_le_mul_of_nonneg_left ?_ zero_le
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_abs_le (hM a)))
    exact hle.trans_lt (ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top)
  have hIpos : 0 < I := by
    have hFm : Measurable fun a => K a ω * ENNReal.ofReal (Real.exp (h a)) :=
      (hKm.comp (measurable_id.prodMk measurable_const)).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp h.continuous).measurable)
    have hFpos (a : Plane) : 0 < K a ω * ENNReal.ofReal (Real.exp (h a)) := by
      have hp : 0 < heatKernel (t - s) (y - a) := by
        unfold heatKernel
        positivity
      refine ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne'
        ((hmass a).1 ω).ne').ne' (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    change 0 < ∫⁻ a, K a ω * ENNReal.ofReal (Real.exp (h a))
    rw [lintegral_pos_iff_support hFm,
      show Function.support (fun a => K a ω * ENNReal.ofReal (Real.exp (h a))) = Set.univ from
        Set.eq_univ_of_forall fun a => (hFpos a).ne']
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  rw [hω h hh]
  change ENNReal.ofReal (Real.exp (evolve η d v ξ s t h ω y)) = I
  unfold evolve
  simp only [hst, ↓reduceIte]
  change ENNReal.ofReal (Real.exp (Real.log I.toReal)) = I
  rw [Real.exp_log (ENNReal.toReal_pos hIpos.ne' hIfin.ne), ENNReal.ofReal_toReal hIfin.ne]

end KPZ.Weak
