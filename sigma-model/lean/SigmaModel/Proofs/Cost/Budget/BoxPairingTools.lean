module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Proofs.Cost.Budget.PairingTools
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! Conditional L² bounds for microscopic fields, used in the pairing sum at L4915. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.CostBudget

open FormCalc Bg

variable {n R d : ℕ} [NeZero R] {β : ℝ}
variable {Q : Finset (Site R R)}
local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n
local notation "Field" => Ω → Idx (Site R R) n d → ℝ

/-- The Gibbs disintegration transports full-law almost-everywhere assertions to the fibres. -/
theorem ae_glue (hn : 0 < n) {P : Ω → Prop} (h : ∀ᵐ η ∂ν, P η) :
    ∀ᵐ η ∂ν, ∀ᵐ q ∂condLaw β Q η, P (glue Q q η) := by
  obtain ⟨κ, _, hκ⟩ := CondUpdateKernel.proof n R R hn β Q
  have hb : Measure.bind ν κ = ν := by
    rw [show (⇑κ) = condUpdate β Q from funext hκ]
    exact (TorusDisintegration.proof n hn β R R).2 Q
  have h' : ∀ᵐ q ∂Measure.bind ν κ, P q := by rwa [hb]
  filter_upwards [Measure.ae_ae_of_ae_comp h'] with η hη
  rw [hκ, condUpdate] at hη
  exact ae_of_ae_map (continuous_glue Q η).measurable.aemeasurable hη

private theorem component_arr (v : Idx (Site R R) n d → ℝ) : component (arr v) = v := by
  have h : Real.sqrt (d.factorial : ℝ) ≠ 0 := by positivity
  funext I
  simp only [arr, component, WithLp.ofLp_toLp, RCLike.ofReal_real_eq_id, id_eq,
    ← mul_assoc, mul_inv_cancel₀ h, one_mul]

private theorem measurable_rep (W : Field) (hW : MemLp (fun q => arr (W q)) 2 ν) :
    ∃ W' : Field, Measurable W' ∧ W =ᵐ[ν] W' := by
  let f := hW.aestronglyMeasurable.mk (fun q => arr (W q))
  refine ⟨fun q => component (f q), ?_, ?_⟩
  · apply Measurable.of_eval
    intro I
    exact measurable_const.mul ((PiLp.continuous_apply 2 _ I).measurable.comp
      hW.aestronglyMeasurable.measurable_mk)
  · filter_upwards [hW.aestronglyMeasurable.ae_eq_mk] with q hq
    change arr (W q) = f q at hq
    rw [← hq, component_arr]

private theorem restriction_norm_le (W : Field) (η : Ω) (q : Config Q n) :
    ‖arr (boxArr Q W η q)‖ ≤ ‖arr (W (glue Q q η))‖ := by
  classical
  let e : Idx Q n d ↪ Idx (Site R R) n d :=
    ⟨fun I k => ((I k).1.val, (I k).2), by
      intro I J h
      funext k
      exact Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun h k)))
        (congrArg (fun a : Site R R × Fin n => a.2) (congrFun h k))⟩
  have hsq : ‖arr (boxArr Q W η q)‖ ^ 2 ≤ ‖arr (W (glue Q q η))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ I : Idx Q n d, ‖arr (W (glue Q q η)) (e I)‖ ^ 2) ≤ _
    rw [← Finset.sum_map Finset.univ e (fun I => ‖arr (W (glue Q q η)) I‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (arr (boxArr Q W η q)), norm_nonneg (arr (W (glue Q q η)))]

private theorem boxArray_memLp (hn : 0 < n) (W : Field)
    (hW : MemLp (fun q => arr (W q)) 2 ν) :
    ∀ᵐ η ∂ν, MemLp (fun q => arr (W (glue Q q η))) 2 (condLaw β Q η) ∧
      MemLp (fun q => arr (boxArr Q W η q)) 2 (condLaw β Q η) := by
  have := isProbabilityMeasure_torusLaw hn β R R
  have hsq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have hF := CondLawFubini.proof n R R hn β ν Q
    ((TorusDisintegration.proof n hn β R R).2 Q) ℝ _ hsq
  obtain ⟨W', hW', he⟩ := measurable_rep W hW
  filter_upwards [hF.1, ae_glue (Q := Q) hn he] with η hη hEq
  have hmf : Measurable (fun q : Config Q n => arr (W' (glue Q q η))) :=
    FibreFields.continuous_arr.measurable.comp (hW'.comp (continuous_glue Q η).measurable)
  have hmr : Measurable (fun q : Config Q n => arr (boxArr Q W' η q)) := by
    apply FibreFields.continuous_arr.measurable.comp
    exact Measurable.of_eval fun I => (measurable_pi_apply _).comp
      (hW'.comp (continuous_glue Q η).measurable)
  have hf : MemLp (fun q => arr (W (glue Q q η))) 2 (condLaw β Q η) :=
    (memLp_two_iff_integrable_sq_norm (hmf.aestronglyMeasurable.congr
      (hEq.mono fun q h => congrArg arr h.symm))).mpr hη
  have hme : AEStronglyMeasurable (fun q => arr (boxArr Q W η q)) (condLaw β Q η) :=
    hmr.aestronglyMeasurable.congr (hEq.mono fun q h => by
      change arr (boxArr Q W' η q) = arr (boxArr Q W η q)
      unfold boxArr
      rw [h])
  exact ⟨hf, hf.mono hme (Filter.Eventually.of_forall (restriction_norm_le W η))⟩

/-- Global L² fields have square-integrable restrictions for almost every exterior. -/
theorem boxArr_memLp_ae (hn : 0 < n) (W : Field) (hW : MemLp (fun q => arr (W q)) 2 ν) :
    ∀ᵐ η ∂ν, MemLp (fun q => arr (boxArr Q W η q)) 2 (condLaw β Q η) :=
  (boxArray_memLp (Q := Q) hn W hW).mono fun _ h => h.2

private theorem boxCls_congr_ae (hn : 0 < n) {W W' : Field} (h : W =ᵐ[ν] W') :
    ∀ᵐ η ∂ν, boxCls β Q W η = boxCls β Q W' η := by
  filter_upwards [ae_glue (Q := Q) hn h] with η hη
  apply cls_congr_ae
  filter_upwards [hη] with q hq
  unfold boxArr
  rw [hq]

omit [NeZero R] in
private theorem measurable_box_pair (hn : 0 < n) (U V : Field)
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun η => ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ) := by
  obtain ⟨κ, hκ, hκe⟩ := CondLawKernel.proof n R R hn β Q
  have hExt : Measurable (exterior Q : Ω → _) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (exterior Q) hExt
  have hke (η : Ω) : κ' η = condLaw β Q η := hκe η
  have hfin (η : Ω) : IsFiniteMeasure (κ' η) := by
    rw [hke]
    have := isProbabilityMeasure_condLaw hn β Q η
    infer_instance
  have hmeas (W : Field) (hW : Measurable W) :
      Measurable (fun z : Ω × Config Q n => boxArr Q W z.1 z.2) := by
    exact Measurable.of_eval fun I => (measurable_pi_apply _).comp
      (hW.comp (LawKernel.continuous_glue_joint Q).measurable)
  have hm := (FibreMeasurable.proof ℝ Q n d Ω κ' hfin (fun _ => 0)
    (fun z => boxArr Q U z.1 z.2) (hmeas U hU)).2.2.1
    (fun z => boxArr Q V z.1 z.2) (hmeas V hV)
  have he : (fun η => ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ) =
      (fun η => ⟪cls (κ' η) (boxArr Q V η),
        (minPair (extGraph ℝ (κ' η) (fun _ => 0) d) (cls (κ' η) (boxArr Q U η))).fst⟫_ℝ) := by
    funext η
    have := hfin η
    rw [minPair_zero_speed]
    unfold boxCls
    rw [hke η]
  rw [he]
  exact hm

private theorem aestronglyMeasurable_box_pair (hn : 0 < n) (U V : Field)
    (hU : MemLp (fun q => arr (U q)) 2 ν) (hV : MemLp (fun q => arr (V q)) 2 ν) :
    AEStronglyMeasurable (fun η => ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ) ν := by
  obtain ⟨U', hmU, heU⟩ := measurable_rep U hU
  obtain ⟨V', hmV, heV⟩ := measurable_rep V hV
  refine (measurable_box_pair (Q := Q) (β := β) hn U' V' hmU hmV).aestronglyMeasurable.congr ?_
  filter_upwards [boxCls_congr_ae (Q := Q) hn heU, boxCls_congr_ae (Q := Q) hn heV]
    with η h₁ h₂
  rw [h₁, h₂]

private theorem boxCls_sq_bound (W : Field) (η : Ω)
    (hf : MemLp (fun q => arr (W (glue Q q η))) 2 (condLaw β Q η))
    (hw : MemLp (fun q => arr (boxArr Q W η q)) 2 (condLaw β Q η)) :
    ‖boxCls β Q W η‖ ^ 2 ≤ ∫ q, ‖arr (W (glue Q q η))‖ ^ 2 ∂condLaw β Q η := by
  let μ := condLaw β Q η
  have hp : ‖boxCls β Q W η‖ ≤ ‖hw.toLp _‖ := by
    rw [boxCls, cls, dite_eq_left hw]
    exact (formSpace ℝ μ d).norm_orthogonalProjectionOnto_apply_le _
  have hLp : ‖hw.toLp _‖ ^ 2 = ∫ q, ‖arr (boxArr Q W η q)‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with q hq
    rw [hq, real_inner_self_eq_norm_sq]
  calc
    _ ≤ ‖hw.toLp _‖ ^ 2 := by gcongr
    _ = _ := hLp
    _ ≤ _ := integral_mono_ae ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw)
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      (Filter.Eventually.of_forall fun q => by
        change ‖arr (boxArr Q W η q)‖ ^ 2 ≤ ‖arr (W (glue Q q η))‖ ^ 2
        gcongr
        exact restriction_norm_le W η q)

/-- The pairing of global L² fields restricted to a common Gibbs fibre is integrable. -/
theorem boxCls_pair_integrable (hn : 0 < n) (U V : Field)
    (hU : MemLp (fun q => arr (U q)) 2 ν) (hV : MemLp (fun q => arr (V q)) 2 ν) :
    Integrable (fun η => ⟪boxCls β Q V η, boxCls β Q U η⟫_ℝ) ν := by
  have := isProbabilityMeasure_torusLaw hn β R R
  have hUbound := (CondLawFubini.proof n R R hn β ν Q
    ((TorusDisintegration.proof n hn β R R).2 Q) ℝ _
    ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU)).2.1
  have hVbound := (CondLawFubini.proof n R R hn β ν Q
    ((TorusDisintegration.proof n hn β R R).2 Q) ℝ _
    ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV)).2.1
  refine ((hUbound.add hVbound).const_mul (1 / 2 : ℝ)).mono'
    (aestronglyMeasurable_box_pair hn U V hU hV) ?_
  filter_upwards [boxArray_memLp (Q := Q) hn U hU, boxArray_memLp (Q := Q) hn V hV]
    with η hu hv
  have h₁ := boxCls_sq_bound U η hu.1 hu.2
  have h₂ := boxCls_sq_bound V η hv.1 hv.2
  refine (norm_inner_le_norm _ _).trans ?_
  change _ ≤ 1 / 2 * ((∫ q, ‖arr (U (glue Q q η))‖ ^ 2 ∂condLaw β Q η) +
    (∫ q, ‖arr (V (glue Q q η))‖ ^ 2 ∂condLaw β Q η))
  nlinarith [sq_nonneg (‖boxCls β Q U η‖ - ‖boxCls β Q V η‖)]

end SigmaModel.CostBudget
