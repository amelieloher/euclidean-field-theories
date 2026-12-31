module

import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Increment
public import KPZ.Statements.Sec05.HelfferSjostrand
public import KPZ.Statements.Foundations.HeightDerivative
public import KPZ.Statements.Foundations.ItoMean
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.FiniteProcess
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Quotient
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Generator
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.GeneratorLimit
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Moments
import KPZ.Proofs.Closed.FoundationsFlowBasic

/-!
# The Helffer–Sjöstrand equation (2.4)

Itô's formula gives the time derivative of the cylinder observable evaluated on
the tangent process. The differentiated semigroup identity identifies the
remaining difference quotient with the height generator.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Laplacian Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Equation

open Foundations Energy

private noncomputable def ratioHeight (c : ℝ) (g g' : Height) : Height :=
  (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).comp (g' - g) - ContinuousMap.const _ c

private theorem continuous_ratioHeight (c : ℝ) :
    Continuous (fun p : Height × Height => ratioHeight c p.1 p.2) :=
  ((ContinuousMap.continuous_postcomp _).comp (continuous_snd.sub continuous_fst)).sub
    continuous_const

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
variable {h : Height} {a : PeriodicHeight l}

private theorem ae_measurable_tangent
    (U : TangentPaths P η d v ξ h a) (hTang : FlowTangent.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (fun ω => flowTangent η d v ξ 0 t h ω a) P := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let c := ‖a‖ + 1
  let T (ω : Ω) : Height × Height := (U.H (t, ω), U.HShift (t, ω))
  let R₀ (p : Height × Height) := ratioHeight c p.1 p.2
  let R := R₀ ∘ T
  have hpar : Measurable (fun ω : Ω => (t, ω)) :=
    (measurable_const (a := t)).prodMk measurable_id
  have hT : Measurable T := (U.H_measurable.prodMk U.HShift_measurable).comp hpar
  have hR₀ : Measurable R₀ := (continuous_ratioHeight c).measurable
  have hm : Measurable R := hR₀.comp hT
  let A := (fun g : Height => toPeriodic l g) ∘ R
  have hAm : Measurable A := (SemigroupDerivative.measurable_toPeriodic hl hlt).comp hm
  refine hAm.aemeasurable.congr ?_
  filter_upwards [U.ae_ratio_tangent hTang hd hv hdl hlt hξ t ht] with ω hw
  apply PeriodicHeight.ext
  intro x
  have hp : IsPeriodic l (R ω) := by
    intro b hb y
    change Real.exp (U.HShift (t, ω) (y + b) - U.H (t, ω) (y + b)) - c =
      Real.exp (U.HShift (t, ω) y - U.H (t, ω) y) - c
    rw [U.HShift_periodic _ b hb y, U.H_periodic _ b hb y]
  change (toPeriodic l (R ω)).1 x = _
  rw [PeriodicHeight.toPeriodic_apply hl hlt (R ω).continuous hp]
  change heightRatio U.H U.HShift t ω x - c = _
  rw [(hw x).1, add_sub_cancel_right]

omit [IsProbabilityMeasure P] in
private theorem continuous_field_fixed_time {Φ : Height → ℝ} {t : ℝ}
    (h : ContDiff ℝ 1 (onTorus l fun g => ∫ ω, Φ (flow η d v ξ 0 t g ω) ∂P)) :
    Continuous (fun u : PeriodicHeight l => fieldDeriv η d v P ξ t Φ u.1.toContinuousMap) := by
  have H := (h.fderiv_right (m := 0) (by norm_num)).continuous
  exact H.congr fun u => by
    unfold fieldDeriv
    rw [show toPeriodic l u.1.toContinuousMap = u from PeriodicHeight.toPeriodic_coe u]

private noncomputable def initialFlow (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (h : Height) (s : ℝ) (ω : Ω) : PeriodicHeight l :=
  if 0 ≤ s then toPeriodic l (flow η d v ξ 0 s h ω) else toPeriodic l h

private theorem initialFlow_ae (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hp : IsPeriodic l h)
    (r : ℝ) (hr : 0 ≤ r) :
    ∀ᵐ ω ∂P, (initialFlow η d v ξ h r ω).1.toContinuousMap = flow η d v ξ 0 r h ω := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr).2.2.1
  filter_upwards [hper] with ω hw
  simp only [initialFlow, hr, ite_true,
    PeriodicHeight.toContinuousMap_toPeriodic hl hlt (hw h hp).1]

private theorem initialFlow_measurable (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (h : Height) (r : ℝ) : Measurable (initialFlow η d v ξ h r) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  by_cases hr : 0 ≤ r
  · let f (z : Height × Ω) := flow η d v ξ 0 r z.1 z.2
    let j (ω : Ω) : Height × Ω := (h, ω)
    have H : Measurable f := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr).1
    have hj : Measurable j := (measurable_const (a := h)).prodMk measurable_id
    have hz : initialFlow η d v ξ h r = (fun g : Height => toPeriodic l g) ∘ f ∘ j :=
      funext fun ω => ite_eq_left hr
    rw [hz]
    exact (SemigroupDerivative.measurable_toPeriodic hl hlt).comp (H.comp hj)
  · have hz : initialFlow η d v ξ h r = fun _ => toPeriodic l h :=
      funext fun _ => ite_eq_right hr
    rw [hz]
    exact measurable_const

private theorem initialFlow_moment (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hp : IsPeriodic l h) (p : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ r in 𝓝[>] 0,
      ∫⁻ ω, ‖initialFlow η d v ξ h r ω‖ₑ ^ p ∂P ≤ M := by
  obtain ⟨M, hM⟩ := (hstart η d v l hd hv hdl hlt Ω P ξ hξ h hp p).2.1 1
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with r hr hru
  have hr : 0 < r := hr
  refine (lintegral_mono_ae ?_).trans (hM r ⟨hr.le, (show r < 1 from hru).le⟩)
  filter_upwards [initialFlow_ae hd hv hdl hlt hξ hp r hr.le] with ω hw
  refine pow_le_pow_left' ?_ _
  change ‖(initialFlow η d v ξ h r ω).1‖ₑ ≤ _
  rw [BoundedContinuousFunction.enorm_eq_iSup_enorm]
  refine iSup_le fun x => ?_
  have hx := congrArg (fun u : Height => u x) hw
  change (initialFlow η d v ξ h r ω).1 x = flow η d v ξ 0 r h ω x at hx
  rw [hx]
  exact le_iSup (fun x => ‖flow η d v ξ 0 r h ω x‖ₑ) x

private theorem initialFlow_tendsto (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hp : IsPeriodic l h) :
    TendstoInMeasure P (initialFlow η d v ξ h) (𝓝[>] 0) (fun _ => toPeriodic l h) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : SecondCountableTopology (PeriodicHeight l) := secondCountable_height hl hlt
  refine tendstoInMeasure_of_square
    (fun r => (initialFlow_measurable hd hv hdl hlt hξ h r).aestronglyMeasurable)
    aestronglyMeasurable_const ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hstart η d v l hd hv hdl hlt Ω P ξ hξ h hp 2).2.2 (by norm_num))
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  apply lintegral_mono_ae
  filter_upwards [initialFlow_ae hd hv hdl hlt hξ hp r hr.le] with ω hw
  refine pow_le_pow_left' ?_ _
  change ‖(initialFlow η d v ξ h r ω - toPeriodic l h).1‖ₑ ≤ _
  rw [BoundedContinuousFunction.enorm_eq_iSup_enorm]
  refine iSup_le fun x => ?_
  have hx := congrArg (fun u : Height => u x) hw
  change (initialFlow η d v ξ h r ω).1 x = flow η d v ξ 0 r h ω x at hx
  change ‖(initialFlow η d v ξ h r ω).1 x - (toPeriodic l h).1 x‖ₑ ≤ _
  rw [hx, PeriodicHeight.toPeriodic_apply hl hlt h.continuous hp]
  exact le_iSup (fun x => ‖flow η d v ξ 0 r h ω x - h x‖ₑ) x

private theorem tangent_generator_limit (h1 : SmoothStart.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hp : IsPeriodic l h)
    {n : ℝ → Height → PeriodicHeight l →L[ℝ] ℝ} {t : ℝ}
    {A : ℝ → Ω → PeriodicHeight l} {b₀ : PeriodicHeight l}
    (hmarkov : ∀ r, 0 ≤ r →
      Integrable (fun ω => n t (flow η d v ξ 0 r h ω) (A r ω)) P)
    (hFc : Continuous (fun u : PeriodicHeight l => n t u.1.toContinuousMap))
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hpoly : ∀ u : PeriodicHeight l, ‖n t u.1.toContinuousMap‖ ≤ C * (1 + ‖u‖) ^ N)
    (hQm : ∀ᶠ r in 𝓝[>] 0, AEMeasurable (fun ω => r⁻¹ • (A r ω - a)) P)
    (hQl : Tendsto (fun r : ℝ => ∫⁻ ω, ‖r⁻¹ • (A r ω - a) - b₀‖ₑ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0)) :
    (∀ᶠ r in 𝓝[>] 0, Integrable (fun ω => n t (flow η d v ξ 0 r h ω) a) P) ∧
    Tendsto (fun r : ℝ => ∫ ω, n t (flow η d v ξ 0 r h ω) (r⁻¹ • (A r ω - a)) ∂P)
      (𝓝[>] 0) (𝓝 (n t h b₀)) := by
  let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let X := initialFlow η d v ξ h
  let F (u : PeriodicHeight l) := n t u.1.toContinuousMap
  let Q (r : ℝ) (ω : Ω) := r⁻¹ • (A r ω - a)
  have hXm (r : ℝ) : Measurable (X r) := initialFlow_measurable hd hv hdl hlt hξ h r
  have hFX (r : ℝ) (hr : 0 ≤ r) :
      ∀ᵐ ω ∂P, F (X r ω) = n t (flow η d v ξ 0 r h ω) :=
    (initialFlow_ae hd hv hdl hlt hξ hp r hr).mono fun _ hw => congrArg (n t) hw
  have hMom (p : ℕ) :
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ r in 𝓝[>] 0, ∫⁻ ω, ‖X r ω‖ₑ ^ p ∂P ≤ M :=
    initialFlow_moment h1 hd hv hdl hlt hξ hp p
  have hXlim : TendstoInMeasure P X (𝓝[>] 0) (fun _ => toPeriodic l h) :=
    initialFlow_tendsto h1 hd hv hdl hlt hξ hp
  have hi : ∀ᶠ r in 𝓝[>] 0, Integrable (fun ω => n t (flow η d v ξ 0 r h ω) a) P := by
    obtain ⟨M, hM, hMb⟩ := hMom N
    filter_upwards [hMb, self_mem_nhdsWithin] with r hb hr
    have hor := integrable_fixed_direction (hXm r) hFc (hC) N hpoly
      (hb.trans_lt hM.lt_top) a
    exact hor.congr ((hFX r (show 0 < r from hr).le).mono fun _ he => congrArg (fun u => u a) he)
  have hInt : ∀ᶠ r in 𝓝[>] 0, Integrable (fun ω => F (X r ω) (Q r ω)) P := by
    filter_upwards [hi, self_mem_nhdsWithin] with r hi hr
    have hr : 0 < r := hr
    have hj := hmarkov r hr.le
    refine ((hj.sub hi).const_mul r⁻¹).congr ?_
    filter_upwards [hFX r hr.le] with ω hw
    simp only [Q, hw, map_smul, map_sub, smul_eq_mul, Pi.sub_apply]
  have hLim := expected_tangent_limit (f := 𝓝[>] (0 : ℝ)) (F := F)
    (X := X) (A := Q) (u := toPeriodic l h) (a := b₀)
    hXm hQm hXlim hQl hFc (hC) N hpoly hMom hInt
  have hf0 : F (toPeriodic l h) b₀ = n t h b₀ := by
    simp only [F, PeriodicHeight.toContinuousMap_toPeriodic hl hlt hp]
  rw [hf0] at hLim
  have heLim : Tendsto (fun r => ∫ ω, n t (flow η d v ξ 0 r h ω) (Q r ω) ∂P)
      (𝓝[>] 0) (𝓝 (n t h b₀)) := by
    refine hLim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply integral_congr_ae
    exact (hFX r (show 0 < r from hr).le).mono fun ω he => congrArg (fun u => u (Q r ω)) he
  exact ⟨hi, heLim⟩

end KPZ.HelfferSjostrand.Equation

open KPZ KPZ.Foundations KPZ.HelfferSjostrand.Equation KPZ.HelfferSjostrand.Energy

/-- Proposition 5.1, the Helffer–Sjöstrand equation (2.4) tested on a smooth periodic direction. -/
public theorem KPZ.partEquation_of (h1 : KPZ.Foundations.SmoothStart.Stmt)
    (h2 : KPZ.Foundations.FlowTangent.Stmt) (h3 : KPZ.Foundations.SemigroupDerivative.Stmt)
    (h4 : KPZ.Foundations.ItoMean.Stmt) : KPZ.FieldAtFixedParameters.partEquation.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ m e φ he hφ hb h hp hh a ha hap t ht
  let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let hc (i : Fin m) := (he i).1.continuous
  let a₀ := toPeriodic l a
  let Φ (g : Height) := φ fun i => ∫ x in cell l, g x * e i x
  let n (r : ℝ) (g : Height) := fieldDeriv η d v P ξ r Φ g
  let b₀ := toPeriodic l (fun x => Δ a x / 2 + fderiv ℝ h x (gradient a x))
  let J (s : ℝ) (ω : Ω) := flowTangent η d v ξ 0 s h ω a₀
  let Q (s : ℝ) (ω : Ω) := s⁻¹ • (J s ω - a₀)
  let F (u : PeriodicHeight l) := n t u.1.toContinuousMap
  have ha₀ : (a₀.1 : Plane → ℝ) = a := funext (PeriodicHeight.toPeriodic_apply hl hlt
    ha.continuous hap)
  have has : ContDiff ℝ (⊤ : ℕ∞) (a₀.1 : Plane → ℝ) := ha₀.symm ▸ ha
  obtain ⟨U⟩ := exists_tangentPaths (η := η) (a := a₀) hd hv hdl hlt hξ hp hh has
  let L := cylinderReadout hl hlt e hc
  have hΦ : onTorus l Φ = φ ∘ L := by
    funext g
    apply congrArg φ
    funext i
    exact (cylinderReadout_apply hl hlt e hc g i).symm
  have hΦg := cylinder_contDiff_growth L (hφ.of_le (by simp)) (hb 1)
  have hs := h3 η d v l hd hv hdl hlt Ω P ξ hξ Φ (hΦ.symm ▸ hΦg.1) (hΦ.symm ▸ hΦg.2)
  have hDiff := (hs.1 t ht).1.differentiable one_ne_zero
  have heI (i : Fin m) : IntegrableOn (e i) (cell l) := integrable_weight hl hlt (hc i)
  obtain ⟨D, htime⟩ := U.time_derivative h1 h2 h3 h4 hd hv hdl hlt hξ e hc
    (fun i => (he i).2) heI φ hφ hb t ht
  obtain ⟨C, N, hC⟩ := hs.2.1 t
  have hpoly (u : PeriodicHeight l) : ‖F u‖ ≤ max C 0 * (1 + ‖u‖) ^ N := by
    have hb := hC t ⟨ht, le_rfl⟩ u.1.toContinuousMap u.isPeriodic
    rw [show toPeriodic l u.1.toContinuousMap = u from PeriodicHeight.toPeriodic_coe u] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hFc : Continuous F := continuous_field_fixed_time (hs.1 t ht).1
  have hQl : Tendsto (fun r => ∫⁻ ω, ‖Q r ω - b₀‖ₑ ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) := by
    have H := U.tangent_quotient_square h1 h2 hd hv hdl hlt hξ has
    rw [ha₀] at H
    exact H
  have hQm : ∀ᶠ r in 𝓝[>] 0, AEMeasurable (Q r) P := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    let op (u : PeriodicHeight l) := r⁻¹ • (u - a₀)
    have hm : Measurable op := ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
    change AEMeasurable (op ∘ J r) P
    exact hm.comp_aemeasurable
      (ae_measurable_tangent U h2 hd hv hdl hlt hξ (show 0 < r from hr).le)
  have hmarkov := ((hs.1 t ht).2 h hp).2 a₀ |>.2.2
  obtain ⟨hi, heLim⟩ := tangent_generator_limit (n := n) (t := t) (A := J) (b₀ := b₀)
    h1 hd hv hdl hlt hξ hp (fun r hr => (hmarkov r hr).1)
    hFc (le_max_right C 0) N hpoly hQm hQl
  have H := generator_of_markov (n := n) (A := J) (b := b₀) ht htime hmarkov hi heLim
  exact ⟨hDiff, D - n t h b₀, H.1, H.2⟩
