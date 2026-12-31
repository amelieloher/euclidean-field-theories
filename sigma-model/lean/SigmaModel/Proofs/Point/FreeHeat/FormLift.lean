module

public import SigmaModel.Proofs.Point.FreeHeat.Pullback
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions

/-! Lifting square-integrable fields for PointFreeGenerator, L7458–L7463 and survey §3.3. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FreeHeat

open ConditionalWave FormCalc

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [SFinite μ]
    (I : Finset (Site t w)) {ν : Measure (Config I n)} {c : ENNReal}

abbrev extendForm (d : Config I n × I → EuclideanSpace ℂ (Fin n)) :
    Config (Site t w) n × Site t w → EuclideanSpace ℂ (Fin n) :=
  extendField I fun q x => d (I.restrict q, x)

private theorem extend_measurable (d : FormL2 ν) : Measurable (extendForm I d) :=
  extendField_measurable I _ fun _x => (Lp.stronglyMeasurable d).measurable.comp
    ((Finset.measurable_restrict I).prodMk measurable_const)

private theorem extend_sq_integral (d : FormL2 ν) :
    (∫⁻ z, ENNReal.ofReal (‖extendForm I d z‖ ^ 2) ∂μ.prod Measure.count) =
      ∫⁻ z, ENNReal.ofReal (‖d z‖ ^ 2) ∂(μ.map I.restrict).prod Measure.count := by
  change (∫⁻ z, ENNReal.ofReal (‖extendField I
    (fun q x => d (I.restrict q, x)) z‖ ^ 2) ∂μ.prod Measure.count) = _
  have hmeas (x : I) : Measurable (fun q : Config (Site t w) n => d (I.restrict q, x)) :=
    (Lp.stronglyMeasurable d).measurable.comp
      ((Finset.measurable_restrict I).prodMk measurable_const)
  rw [extendField_lintegral I _ hmeas]
  rw [lintegral_prod _
    ((Lp.stronglyMeasurable d).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  have hm : Measurable (fun q : Config I n =>
      ∫⁻ x : I, ENNReal.ofReal (‖d (q, x)‖ ^ 2) ∂Measure.count) := by
    simp_rw [lintegral_count, tsum_fintype]
    exact Finset.measurable_sum _ fun x _ => ((Lp.stronglyMeasurable d).measurable.comp
      (measurable_id.prodMk measurable_const)).norm.pow_const 2 |>.ennreal_ofReal
  rw [lintegral_map hm (Finset.measurable_restrict I)]
  apply lintegral_congr
  intro q
  rw [oneArray_norm_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    lintegral_count, tsum_fintype]

theorem extend_sq_le (h : μ.map I.restrict ≤ c • ν) (d : FormL2 ν) :
    (∫⁻ z, ENNReal.ofReal (‖extendForm I d z‖ ^ 2) ∂μ.prod Measure.count) ≤
      c * ENNReal.ofReal (‖d‖ ^ 2) := by
  rw [extend_sq_integral, lp_lintegral_sq, ← smul_eq_mul, ← lintegral_smul_measure]
  apply lintegral_mono' _ le_rfl
  rw [← Measure.prod_smul_left]
  exact Measure.prod_mono h le_rfl

theorem extend_memLp (hc : c ≠ ⊤) (h : μ.map I.restrict ≤ c • ν) (d : FormL2 ν) :
    MemLp (extendForm I d) 2 (μ.prod Measure.count) :=
  memLp_of_lintegral_sq_ne_top (extend_measurable I d).aestronglyMeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top)
      (extend_sq_le I h d))

omit [SFinite μ] in
/-- Almost-everywhere equality survives restriction of configurations and zero extension
of labels. -/
theorem extend_ae_eq (h : μ.map I.restrict ≤ c • ν)
    {d e : Config I n × I → EuclideanSpace ℂ (Fin n)}
    (he : d =ᵐ[ν.prod Measure.count] e) :
    extendForm I d =ᵐ[μ.prod Measure.count] extendForm I e := by
  have hv : ∀ᵐ q ∂ν, ∀ x : I, d (q, x) = e (q, x) :=
    (Measure.ae_ae_of_ae_prod he).mono fun _ hq => Measure.ae_count_iff.mp hq
  have hm : Measure.QuasiMeasurePreserving I.restrict μ ν :=
    ⟨Finset.measurable_restrict I, Measure.absolutelyContinuous_of_le_smul h⟩
  have ha := (Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := (Measure.count : Measure (Site t w)))).ae (hm.ae hv)
  filter_upwards [ha] with z hz
  by_cases hx : z.2 ∈ I
  · simpa [extendForm, extendField, hx] using hz ⟨z.2, hx⟩
  · simp [extendForm, extendField, hx]

/-- Zero-extended pullback of form classes is a bounded linear map. -/
def formLift (hc : c ≠ ⊤) (h : μ.map I.restrict ≤ c • ν) :
    FormL2 ν →L[ℂ] FormL2 μ :=
  LinearMap.mkContinuous
    { toFun := fun d => (extend_memLp I hc h d).toLp _
      map_add' := fun d e => by
        apply Lp.ext
        filter_upwards [(extend_memLp I hc h (d + e)).coeFn_toLp,
          (extend_memLp I hc h d).coeFn_toLp, (extend_memLp I hc h e).coeFn_toLp,
          extend_ae_eq I h (Lp.coeFn_add d e),
          Lp.coeFn_add ((extend_memLp I hc h d).toLp _) ((extend_memLp I hc h e).toLp _)]
          with z hde hd he hsum ha
        rw [hde, hsum, ha]
        change extendForm I (⇑d + ⇑e) z = _
        by_cases hz : z.2 ∈ I <;> simp [extendForm, extendField, hz, hd, he]
      map_smul' := fun a d => by
        apply Lp.ext
        filter_upwards [(extend_memLp I hc h (a • d)).coeFn_toLp,
          (extend_memLp I hc h d).coeFn_toLp, extend_ae_eq I h (Lp.coeFn_smul a d),
          Lp.coeFn_smul a ((extend_memLp I hc h d).toLp _)]
          with z ha hd hs hsm
        simp only [RingHom.id_apply]
        rw [ha, hs, hsm]
        change extendForm I (a • ⇑d) z = _
        by_cases hz : z.2 ∈ I <;> simp [extendForm, extendField, hz, hd] }
    (Real.sqrt c.toReal) (fun d => by
      have hh := extend_sq_le I h d
      let p := (extend_memLp I hc h d).toLp _
      change ‖p‖ ≤ Real.sqrt c.toReal * ‖d‖
      have hp := lp_lintegral_sq p
      rw [lintegral_congr_ae ((extend_memLp I hc h d).coeFn_toLp.mono
        fun z hz => congrArg (fun v => ENNReal.ofReal (‖v‖ ^ 2)) hz)] at hp
      rw [← hp] at hh
      have hsq := ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) hh
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (sq_nonneg _)] at hsq
      nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := c)),
        mul_nonneg (Real.sqrt_nonneg c.toReal) (norm_nonneg d)])

theorem formLift_ae (hc : c ≠ ⊤) (h : μ.map I.restrict ≤ c • ν) (d : FormL2 ν) :
    formLift I hc h d =ᵐ[μ.prod Measure.count] extendForm I d :=
  (extend_memLp I hc h d).coeFn_toLp

end

end SigmaModel.FreeHeat
