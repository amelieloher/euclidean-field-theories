module

public import SigmaModel.Proofs.Range.Tail.Pairing
public import SigmaModel.Proofs.Range.Tail.GraphIntegral
public import SigmaModel.Proofs.Range.Gap.Support
public import SigmaModel.Proofs.Range.Orbit.SpectralEnergy
public import SigmaModel.Proofs.Range.Upper.InverseUnique
public import SigmaModel.Proofs.Model.Heat.Semigroup

/-!
# RelaxHeatInverse (P2:L6351–6354, L6549, L6576–6593)

The scalar and gradient orbits have Bochner integrals in the closed graph.
The weak equation follows by integrating the heat derivative; uniqueness
identifies the gradient integral with the inverse.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace SigmaModel
open Bg.Spectrum

namespace RangeTail

variable {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} {μ : Measure (Config ι n)}
variable {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ}

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem weighted_scalar_integrable (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {g v : ℝ} (hgv : 0 < g + v) {f : FunL2 μ} (hf : RelaxSpectralSupport P g f) :
    IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • heat μ t f) (Ioi 0) := by
  have hcont := (Bg.SpectrumHeatSemigroup.proof _ _ _ P hP).1 f
  have hc : Continuous (fun t : ℝ => (Real.exp (-v * t) : ℂ) • heat μ t f) := by
    simp_rw [hh]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul hcont
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hgv) 0).mul_const ‖f‖).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
    with t ht
  rw [hh]
  exact cutoff_weighted_heat_norm hP.calculus hf ht.le

private theorem weighted_gradient_integrable (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {g v : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) (hgv : 0 < g + v)
    {f : FunL2 μ} (hf : RelaxSpectralSupport P g f)
    {U : ℝ → FormL2 μ} (hU : IsRelaxHeatOrbit f U) :
    IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • U t) (Ioi 0) := by
  let W := fun t : ℝ => (Real.exp (-v * t) : ℂ) • U t
  let E := fun t : ℝ => Real.exp ((g + v) * t) * ‖W t‖ ^ 2
  have hE : IntegrableOn E (Ioi 0) :=
    (RelaxSpectralEnergy.proof ι n μ P hP hh g v hg hv hgv f U hf hU).1
  have hExp := integrableOn_exp_mul_Ioi (neg_neg_of_pos hgv) 0
  have hc : ContinuousOn W (Ioi 0) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.smul hU.1
  refine (hE.add hExp).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [] with t
  change ‖W t‖ ≤ E t + Real.exp (-(g + v) * t)
  let a := Real.exp ((g + v) * t / 2)
  let b := Real.exp (-(g + v) * t / 2)
  have ha : a ^ 2 = Real.exp ((g + v) * t) := by
    dsimp [a]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hb : b ^ 2 = Real.exp (-(g + v) * t) := by
    dsimp [b]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← Real.exp_add, show (g + v) * t / 2 + -(g + v) * t / 2 = 0 by ring,
      Real.exp_zero]
  have hsq : 0 ≤ (a * ‖W t‖ - b) ^ 2 := sq_nonneg _
  have hcross : (a * ‖W t‖) * b = ‖W t‖ := by
    rw [mul_right_comm, hab, one_mul]
  unfold E
  rw [← ha, ← hb]
  nlinarith [norm_nonneg (W t)]

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem heat_graph_pair_deriv (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {f : FunL2 μ} {U : ℝ → FormL2 μ} (hU : IsRelaxHeatOrbit f U)
    {p : WithLp 2 (FunL2 μ × FormL2 μ)} (hp : p ∈ gradGraph μ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪p.fst, heat μ s f⟫_ℂ) (-⟪p.snd, U t⟫_ℂ) t := by
  obtain ⟨_, _, _, _, ⟨d, hd, ha⟩, hder⟩ :=
    Bg.SpectrumSmoothing.proof _ _ _ P hP t f ht
  have hU' : WithLp.toLp 2 (Bg.Spectrum.heat P t f, U t) ∈ gradGraph μ := by
    rw [← hh]
    exact hU.2 t ht
  have hdiff : WithLp.toLp 2 ((0 : FunL2 μ), d - U t) ∈ gradGraph μ := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using
      (gradGraph μ).sub_mem hd hU'
  have hdU : d = U t := sub_eq_zero.mp (hP.graph.single_valued _ hdiff)
  have he := congrArg (starRingEnd ℂ) (ha p hp)
  simp only [inner_conj_symm] at he
  have hder' := ((innerSL ℂ p.fst).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hder
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, inner_neg_right, ← hh, he, hdU] using hder'

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem integrated_adjoint (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {g v : ℝ} (hgv : 0 < g + v)
    {f : FunL2 μ} (hf : RelaxSpectralSupport P g f)
    {U : ℝ → FormL2 μ} (hU : IsRelaxHeatOrbit f U)
    (hi : IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • heat μ t f) (Ioi 0))
    (hj : IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • U t) (Ioi 0)) :
    Bg.GraphAdjoint (gradGraph μ)
      (∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • U t)
      (f - (v : ℂ) • ∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • heat μ t f) := by
  intro w hw
  let a := fun t : ℝ => (Real.exp (-v * t) : ℂ) • heat μ t f
  let b := fun t : ℝ => (Real.exp (-v * t) : ℂ) • U t
  let Q := fun t : ℝ => ⟪w.fst, a t⟫_ℂ
  let D := fun t : ℝ => -(⟪w.snd, b t⟫_ℂ + (v : ℂ) * Q t)
  have hc := (Bg.SpectrumHeatSemigroup.proof _ _ _ P hP).1 f
  have hQ : Continuous Q := continuous_const.inner (by
    unfold a
    simp_rw [hh]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul hc)
  have hD (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt Q (D t) t := by
    have hd := heat_graph_pair_deriv hP hh hU hw ht
    have hexp : HasDerivAt (fun s : ℝ => (Real.exp (-v * s) : ℂ))
        ((Real.exp (-v * t) : ℂ) * (-(v : ℂ))) t := by
      convert (((hasDerivAt_id t).const_mul (-v)).exp.ofReal_comp) using 1 <;>
        simp only [id_eq, mul_comm]
      push_cast
      ring
    simp only [Q, a, b, D, inner_smul_right]
    convert hexp.mul hd using 1
    ring
  have hQi : IntegrableOn Q (Ioi 0) := (innerSL ℂ w.fst).integrable_comp hi
  have hbi : IntegrableOn (fun t => ⟪w.snd, b t⟫_ℂ) (Ioi 0) :=
    (innerSL ℂ w.snd).integrable_comp hj
  have hDi : IntegrableOn D (Ioi 0) := (hbi.add (hQi.const_mul _)).neg
  have hlim : Tendsto Q atTop (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => ‖w.fst‖ * (Real.exp (-(g + v) * t) * ‖f‖))
        atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hgv)).2 tendsto_id)
      simpa using (h.mul_const ‖f‖).const_mul ‖w.fst‖
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [a, hh] using cutoff_weighted_heat_norm hP.calculus hf ht)
      (norm_nonneg _))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hQ.continuousWithinAt hD hDi hlim
  have hzero : Q 0 = ⟪w.fst, f⟫_ℂ := by
    have hz : Bg.Spectrum.heatSymbol 0 = fun _ => 1 := by
      funext r
      simp [Bg.Spectrum.heatSymbol]
    simp [Q, a, hh, Bg.Spectrum.heat, hz, hP.calculus.one]
  change (∫ t in Ioi (0 : ℝ), -(⟪w.snd, b t⟫_ℂ + (v : ℂ) * Q t)) = _ at h
  rw [integral_neg, integral_add hbi (hQi.const_mul _), integral_const_mul, zero_sub,
    neg_inj, hzero] at h
  change (∫ t in Ioi (0 : ℝ), (innerSL ℂ w.snd) (b t)) +
    (v : ℂ) * ∫ t in Ioi (0 : ℝ), (innerSL ℂ w.fst) (a t) = _ at h
  rw [(innerSL ℂ w.snd).integral_comp_comm hj, (innerSL ℂ w.fst).integral_comp_comm hi] at h
  have he : ⟪w.snd, ∫ t in Ioi (0 : ℝ), b t⟫_ℂ =
      ⟪w.fst, f - (v : ℂ) • ∫ t in Ioi (0 : ℝ), a t⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right]
    exact eq_sub_of_add_eq h
  simpa only [inner_conj_symm, a, b] using (congrArg (starRingEnd ℂ) he).symm

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem gradient_integral_inverse (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {g v : ℝ} (hgv : 0 < g + v)
    {F : WithLp 2 (FunL2 μ × FormL2 μ)} (hF : F ∈ gradGraph μ)
    (hf : RelaxSpectralSupport P g F.fst)
    {U : ℝ → FormL2 μ} (hU : IsRelaxHeatOrbit F.fst U)
    (hi : IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • heat μ t F.fst) (Ioi 0))
    (hj : IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • U t) (Ioi 0)) :
    IsGradientInverse μ v F.snd (∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • U t) := by
  let u := ∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • heat μ t F.fst
  let X := ∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • U t
  have hm : WithLp.toLp 2 (u, X) ∈ gradGraph μ := by
    apply integral_graph hP.graph.closed hi hj
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    exact (gradGraph μ).smul_mem (Real.exp (-v * t) : ℂ) (hU.2 t ht)
  have ha : Bg.GraphAdjoint (gradGraph μ) X (F.fst - (v : ℂ) • u) :=
    integrated_adjoint hP hh hgv hf hU hi hj
  refine ⟨subset_closure ⟨u, hm⟩, F.fst - (v : ℂ) • u, F.snd - (v : ℂ) • X,
    ha, ?_, sub_add_cancel _ _⟩
  exact (gradGraph μ).sub_mem hF ((gradGraph μ).smul_mem _ hm)

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem gradient_integral_pairing (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {F G : WithLp 2 (FunL2 μ × FormL2 μ)} (hG : G ∈ gradGraph μ)
    {U V : ℝ → FormL2 μ} (hU : IsRelaxHeatOrbit F.fst U) (hV : IsRelaxHeatOrbit G.fst V)
    {v : ℝ}
    (hj : IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • U t) (Ioi 0)) :
    ⟪G.snd, ∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • U t⟫_ℂ =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ := by
  change (innerSL ℂ G.snd) (∫ t in Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • U t) = _
  rw [← (innerSL ℂ G.snd).integral_comp_comm hj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
    with t ht
  have hder := heat_graph_pair_deriv hP hh hU hG ht
  have ht' : 0 < t / 2 := by exact half_pos ht
  have hV' : WithLp.toLp 2 (Bg.Spectrum.heat P (t / 2) G.fst, V (t / 2)) ∈
      gradGraph μ := by simpa only [← hh] using hV.2 (t / 2) ht'
  have hU' : WithLp.toLp 2 (Bg.Spectrum.heat P (t / 2) F.fst, U (t / 2)) ∈
      gradGraph μ := by simpa only [← hh] using hU.2 (t / 2) ht'
  have hs := Bg.SpectrumCorrelationDerivative.proof _ _ _ P hP t G.fst F.fst _ _ ht hV' hU'
  simp_rw [← hh] at hs
  have he := hder.unique hs
  simp only [innerSL_apply_apply, inner_smul_right, neg_inj.mp he]

end RangeTail

theorem RelaxHeatInverse.proof : RelaxHeatInverse.Stmt := by
  intro ι _ _ _ n μ _ hclosed g hg hgap v hv F G hF hG hcent U V hU hV X hX
  obtain ⟨P, hP, _, hh⟩ := ModelHeatCalculus.proof μ hclosed
  have hf := RelaxGapSupport.proof ι n μ P hP g hg hgap F.fst hcent
  have hgv : 0 < g + v := by linarith
  have hi := RangeTail.weighted_scalar_integrable hP hh hgv hf
  have hj := RangeTail.weighted_gradient_integrable hP hh hg.le hv hgv hf hU
  have hx := RangeTail.gradient_integral_inverse hP hh hgv hF hf hU hi hj
  have he := RelaxUpper.inverse_unique hv hX hx
  refine ⟨hj, he, RangeTail.split_integrable hP hh hU hV hv le_rfl, ?_⟩
  rw [he]
  exact RangeTail.gradient_integral_pairing hP hh hG hU hV hj

end SigmaModel
