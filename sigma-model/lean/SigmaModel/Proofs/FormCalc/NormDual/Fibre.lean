module

public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Proofs.FormCalc.NormDual.Projection
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm
public import SigmaModel.Proofs.Cost.ExteriorTwo.MeasureNorm

/-! Fibre measurability, contraction, and representatives on the exterior (L4923–L4926). -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FormCalc.NormDualTools

open Bg

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ}
  {β r : ℝ} {Q : Finset (Site t w)}

local notation "Ω" => Config (Site t w) n
local notation "X" => Config {x : Site t w // x ∉ Q} n
local notation "Field" => Ω → Idx (Site t w) n p → 𝕜

/-- Inclusion of the component labels of a finite region. -/
@[expose] def boxIndex (Q : Finset (Site t w)) (I : Idx Q n p) :
    Idx (Site t w) n p := fun k => ((I k).1, (I k).2)

theorem boxIndex_injective : Function.Injective
    (boxIndex Q : Idx Q n p → Idx (Site t w) n p) := by
  intro I J h
  funext k
  exact Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun h k)))
    (congrArg (fun a : Site t w × Fin n => a.2) (congrFun h k))

/-- Read the components with all labels in the region. -/
@[expose] noncomputable def localArray (Q : Finset (Site t w)) (U : Field) (η : Ω) :
    Arr 𝕜 Q n p := arr (fun I => U η (boxIndex Q I))

theorem localArray_measurable (U : Field) (hU : Measurable U) :
    Measurable (localArray Q U) :=
  FibreFields.continuous_arr.measurable.comp
    (Measurable.of_eval fun I => (measurable_pi_apply (boxIndex Q I)).comp hU)

theorem localArray_glue (U : Field) (η : Ω) (q : Config Q n) :
    localArray Q U (glue Q q η) = arr (boxArr Q U η q) := rfl

theorem glue_restrict_self (η : Ω) : glue Q (Q.restrict η) η = η := by
  funext x
  by_cases hx : x ∈ Q <;> simp [glue, hx]

theorem restrict_glue (η : Ω) (q : Config Q n) : Q.restrict (glue Q q η) = q := by
  funext x
  exact glue_of_mem q η x.property

theorem exterior_glue (η : Ω) (q : Config Q n) :
    exterior Q (glue Q q η) = exterior Q η := by
  funext x
  exact glue_of_notMem q η x.property

theorem measurable_exterior : Measurable (exterior Q : Ω → X) :=
  Measurable.of_eval fun x => measurable_pi_apply x.val

private def join (z : X × Config Q n) : Ω :=
  fun x => if h : x ∈ Q then z.2 ⟨x, h⟩ else z.1 ⟨x, h⟩

private theorem join_glue (η : Ω) (q : Config Q n) :
    join (exterior Q η, q) = glue Q q η := by
  funext x
  by_cases hx : x ∈ Q <;> simp [join, exterior, glue, hx]

private theorem measurable_join : Measurable (join : X × Config Q n → Ω) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ Q
  · simp only [join, hx, dite_true]
    exact (measurable_pi_apply (⟨x, hx⟩ : Q)).comp measurable_snd
  · simp only [join, hx, dite_false]
    exact (measurable_pi_apply (⟨x, hx⟩ : {x // x ∉ Q})).comp measurable_fst

private def exteriorField (U : Field) (z : X × Config Q n) : Idx Q n p → 𝕜 :=
  fun I => U (join z) (boxIndex Q I)

private theorem measurable_exteriorField (U : Field) (hU : Measurable U) :
    Measurable (exteriorField (Q := Q) U) :=
  Measurable.of_eval fun I => (measurable_pi_apply (boxIndex Q I)).comp
    (hU.comp measurable_join)

omit [RCLike 𝕜] in
private theorem exteriorField_eq (U : Field) (η : Ω) :
    (fun q => exteriorField U (exterior Q η, q)) = boxArr Q U η := by
  funext q I
  unfold exteriorField boxArr boxIndex
  rw [join_glue]

/-- Measurability, exterior dependence, and jointly measurable representatives of the
first component of the conditional resolvent. -/
theorem boxPair_representative (hn : 0 < n) (U : Field) (hU : Measurable U) :
    (Measurable fun η => ‖(boxPair β r Q U η).fst‖) ∧
    (∀ η η' : Ω, exterior Q η = exterior Q η' →
      ‖(boxPair β r Q U η).fst‖ = ‖(boxPair β r Q U η').fst‖) ∧
    ∃ Y : X × Config Q n → Idx Q n p → 𝕜, Measurable Y ∧
      ∀ η, IsClass (boxPair β r Q U η).fst (fun q => Y (exterior Q η, q)) := by
  obtain ⟨κ, hκ, hk⟩ := CondLawKernel.proof n t w hn β Q
  let P := fun ξ : X => minPair (extGraph 𝕜 (κ ξ) (fun _ => r / √β) p)
    (cls (κ ξ) (fun q => exteriorField U (ξ, q)))
  have hP (η : Ω) : ‖(P (exterior Q η)).fst‖ = ‖(boxPair β r Q U η).fst‖ := by
    simp only [P, exteriorField_eq, boxPair, boxCls]
    exact congrArg (fun ν => ‖(minPair (extGraph 𝕜 ν (fun _ => r / √β) p)
      (cls ν (boxArr Q U η))).fst‖) (hk η)
  have hm := (FibreMeasurable.proof 𝕜 Q n p X κ (fun _ => inferInstance)
    (fun _ => r / √β) _ (measurable_exteriorField U hU)).2.1
  refine ⟨?_, ?_, ?_⟩
  · have he : (fun η => ‖(P (exterior Q η)).fst‖) =
        (fun η => ‖(boxPair β r Q U η).fst‖) := funext hP
    rw [← he]
    exact hm.comp measurable_exterior
  · intro η η' he
    rw [← hP η, ← hP η', he]
  obtain ⟨Y, T, hY, _, hYT⟩ := FibreFields.exists_joint_representatives κ
    (fun _ => inferInstance) (fun _ => r / √β) _ (measurable_exteriorField U hU)
  refine ⟨Y, hY, fun η => ?_⟩
  have h := (hYT (exterior Q η)).1
  simp only [exteriorField_eq] at h
  exact Eq.mp (congrArg (fun ν => IsClass (minPair (extGraph 𝕜 ν (fun _ => r / √β) p)
    (cls ν (boxArr Q U η))).fst (fun q => Y (exterior Q η, q))) (hk η)) h

/-- The extended fibre square norm, raised to any exponent at least two,
is bounded by the corresponding conditional moment of the array. -/
theorem boxPair_moment_le (hn : 0 < n) (U : Field) (hU : Measurable U)
    (s : ℝ) (hs : 2 ≤ s) (η : Ω) :
    ENNReal.ofReal ‖(boxPair β r Q U η).fst‖ ^ s ≤
      ∫⁻ q, ‖localArray Q U (glue Q q η)‖ₑ ^ s ∂condLaw β Q η := by
  have := isProbabilityMeasure_condLaw hn β Q η
  let f := fun q => localArray Q U (glue Q q η)
  have hf : Measurable f := (localArray_measurable U hU).comp (continuous_glue Q η).measurable
  have hc : ENNReal.ofReal ‖(boxPair β r Q U η).fst‖ ≤ eLpNorm f 2 (condLaw β Q η) :=
    (ENNReal.ofReal_le_ofReal (minPair_fst_norm_le _ _)).trans (cls_norm_le _)
  have hb := hc.trans (eLpNorm_le_eLpNorm_of_exponent_le
    (f := f) (μ := condLaw β Q η) (q := ENNReal.ofReal s)
    (by simpa using ENNReal.ofReal_le_ofReal hs))
  have hs₀ : 0 < s := by linarith
  refine (ENNReal.rpow_le_rpow hb hs₀.le).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hs₀) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hs₀.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hs₀.ne', ENNReal.rpow_one]

/-- Measurability of the norm of the source's projected fibre class. -/
theorem boxCls_norm_measurable (hn : 0 < n) (U : Field) (hU : Measurable U) :
    Measurable fun η => ‖boxCls β Q U η‖ := by
  obtain ⟨κ, hκ, hk⟩ := CondLawKernel.proof n t w hn β Q
  have hm := CostExteriorTwo.measurable_norm_cls κ (fun _ => inferInstance)
    _ (measurable_exteriorField U hU)
  have he : (fun η : Ω => ‖cls (κ (exterior Q η))
      (fun q => exteriorField U (exterior Q η, q))‖) = fun η => ‖boxCls β Q U η‖ := by
    funext η
    rw [exteriorField_eq]
    exact congrArg (fun ν => ‖cls ν (boxArr Q U η)‖) (hk η)
  rw [← he]
  exact hm.comp measurable_exterior

/-- The integrated squared norm of a projected fibre class is bounded by the
global square norm. -/
theorem boxCls_sq_le {μ : Measure Ω} (hn : 0 < n)
    (hμ : μ.bind (condUpdate β Q) = μ) (U : Field) (hU : Measurable U) :
    (∫⁻ η, ENNReal.ofReal (‖boxCls β Q U η‖ ^ 2) ∂μ) ≤
      eLpNorm (localArray Q U) 2 μ ^ (2 : ℕ) := by
  have hm := localArray_measurable (Q := Q) U hU
  rw [CostAdjoint.eLpNorm_two_sq hm.aestronglyMeasurable,
    ← CostAdjoint.lintegral_cond Q hn hμ _ (hm.norm.pow_const 2).ennreal_ofReal]
  apply lintegral_mono
  intro η
  dsimp only
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
  have he := CostAdjoint.eLpNorm_two_sq (μ := condLaw β Q η)
    (hm.comp (continuous_glue Q η).measurable).aestronglyMeasurable
  change eLpNorm (fun q => localArray Q U (glue Q q η)) 2 (condLaw β Q η) ^ (2 : ℕ) =
    _ at he
  change _ ≤ ∫⁻ q, ENNReal.ofReal (‖(localArray Q U ∘ fun q => glue Q q η) q‖ ^ 2)
    ∂condLaw β Q η
  rw [← he]
  exact pow_le_pow_left' (cls_norm_le _) 2

/-- The conditional resolvent contracts every extended global norm of exponent at least two. -/
theorem slowNorm_le (μ : Measure Ω) (hn : 0 < n)
    (hμ : μ.bind (condUpdate β Q) = μ) (U : Field) (hU : Measurable U)
    (s : ℝ) (hs : 2 ≤ s) :
    slowNorm β r Q s U μ ≤ eLpNorm (localArray Q U) (ENNReal.ofReal s) μ := by
  have hm := (boxPair_representative (Q := Q) (β := β) (r := r) hn U hU).1
  have hs₀ : 0 < s := by linarith
  unfold slowNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hs₀) ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hs₀) ENNReal.ofReal_ne_top
      (localArray_measurable U hU).aestronglyMeasurable,
    ENNReal.toReal_ofReal hs₀.le,
    ← CostAdjoint.lintegral_cond Q hn hμ _ ((localArray_measurable U hU).enorm.pow_const s)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono
  intro η
  dsimp only
  rw [Real.enorm_eq_ofReal (norm_nonneg _)]
  exact boxPair_moment_le hn U hU s hs η

/-- Symmetry of the conditional resolvent pairing. -/
theorem boxPair_inner (U V : Field) (η : Ω) :
    ⟪(boxPair β r Q V η).fst, boxCls β Q U η⟫_𝕜 =
      ⟪boxCls β Q V η, (boxPair β r Q U η).fst⟫_𝕜 :=
  minPair_fst_inner _ _ _

end SigmaModel.FormCalc.NormDualTools
