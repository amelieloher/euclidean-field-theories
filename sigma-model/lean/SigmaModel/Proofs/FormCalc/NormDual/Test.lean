module

public import SigmaModel.Proofs.FormCalc.NormDual.Fibre
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The attaining global field for the fixed bounded exterior weight at L4926. -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FormCalc.NormDualTools

open Bg

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ}
  {β r : ℝ} {Q : Finset (Site t w)}

local notation "Ω" => Config (Site t w) n
local notation "X" => Config {x : Site t w // x ∉ Q} n
local notation "Field" => Ω → Idx (Site t w) n p → 𝕜

private noncomputable def extendArray (A : Idx Q n p → 𝕜) : Idx (Site t w) n p → 𝕜 :=
  Function.extend (boxIndex Q) A 0

private theorem extendArray_apply (A : Idx Q n p → 𝕜) (I : Idx Q n p) :
    extendArray A (boxIndex Q I) = A I :=
  boxIndex_injective.extend_apply _ _ _

private theorem measurable_extendArray :
    Measurable (extendArray : (Idx Q n p → 𝕜) → _) := by
  classical
  apply Measurable.of_eval
  intro I
  by_cases h : I ∈ Set.range (boxIndex Q : Idx Q n p → _)
  · obtain ⟨J, rfl⟩ := h
    simp only [extendArray_apply]
    exact measurable_pi_apply J
  · have he : (fun A : Idx Q n p → 𝕜 => extendArray A I) = fun _ => 0 := by
      funext A
      exact Function.extend_apply' A (fun _ : Idx (Site t w) n p => 0) I h
    rw [he]
    exact measurable_const

private noncomputable def liftField (d : Ω → ℝ)
    (Y : X × Config Q n → Idx Q n p → 𝕜) : Field :=
  fun η => extendArray (fun I => (d η : 𝕜) * Y (exterior Q η, Q.restrict η) I)

private theorem measurable_liftField (d : Ω → ℝ) (hd : Measurable d)
    (Y : X × Config Q n → Idx Q n p → 𝕜) (hY : Measurable Y) :
    Measurable (liftField d Y) := by
  apply measurable_extendArray.comp
  refine Measurable.of_eval fun I => ?_
  exact (RCLike.continuous_ofReal.measurable.comp hd).mul
    ((measurable_pi_apply I).comp (hY.comp
      (measurable_exterior.prodMk (Finset.measurable_restrict Q))))

private theorem liftField_boxArr (d : Ω → ℝ)
    (hd : ∀ η η' : Ω, exterior Q η = exterior Q η' → d η = d η')
    (Y : X × Config Q n → Idx Q n p → 𝕜) (η : Ω) :
    boxArr Q (liftField d Y) η = fun q I => (d η : 𝕜) * Y (exterior Q η, q) I := by
  funext q I
  change extendArray (fun J => (d (glue Q q η) : 𝕜) *
    Y (exterior Q (glue Q q η), Q.restrict (glue Q q η)) J) (boxIndex Q I) = _
  rw [extendArray_apply, exterior_glue, restrict_glue, hd _ _ (exterior_glue η q)]

/-- Integrated square norm of any global test with specified fibre representatives. -/
theorem localArray_sq_eq {μ : Measure Ω} (hn : 0 < n)
    (hμ : μ.bind (Bg.condUpdate β Q) = μ) (Φ : Field) (hΦ : Measurable Φ)
    (V : ∀ η : Ω, FormSp 𝕜 (condLaw β Q η) p)
    (hV : ∀ η, IsClass (V η) (boxArr Q Φ η)) :
    eLpNorm (localArray Q Φ) 2 μ ^ (2 : ℕ) =
      ∫⁻ η, ENNReal.ofReal (‖V η‖ ^ 2) ∂μ := by
  have hm := localArray_measurable (Q := Q) Φ hΦ
  rw [CostAdjoint.eLpNorm_two_sq hm.aestronglyMeasurable,
    ← CostAdjoint.lintegral_cond Q hn hμ _ (hm.norm.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  intro η
  have he := CostAdjoint.eLpNorm_two_sq (μ := condLaw β Q η)
    (hm.comp (continuous_glue Q η).measurable).aestronglyMeasurable
  change eLpNorm (fun q => arr (boxArr Q Φ η q)) 2 (condLaw β Q η) ^ (2 : ℕ) =
    (∫⁻ q, ENNReal.ofReal (‖localArray Q Φ (glue Q q η)‖ ^ 2) ∂condLaw β Q η) at he
  rw [← he, class_eLpNorm (hV η), ENNReal.ofReal_pow (norm_nonneg _) 2]

/-- Every measurable exterior multiplier admits a globally measurable test whose
fibre class is the corresponding multiple of the resolvent. -/
theorem exists_weighted_test (hn : 0 < n) (U : Field) (hU : Measurable U)
    (d : Ω → ℝ) (hd : Measurable d)
    (hdext : ∀ η η' : Ω, exterior Q η = exterior Q η' → d η = d η') :
    ∃ Φ : Field, Measurable Φ ∧ ∀ η,
      IsClass ((d η : 𝕜) • (boxPair β r Q U η).fst) (boxArr Q Φ η) := by
  obtain ⟨_, _, Y, hY, hrep⟩ :=
    boxPair_representative (Q := Q) (β := β) (r := r) hn U hU
  refine ⟨liftField d Y, measurable_liftField d hd Y hY, fun η => ?_⟩
  rw [liftField_boxArr d hdext Y η]
  exact class_smul _ (hrep η)

/-- The pairing with a scalar multiple of the fibre resolvent representative is the
corresponding real weighted square norm. -/
theorem weighted_test_pairing (U Φ : Field) (d : Ω → ℝ)
    (hΦ : ∀ η, IsClass ((d η : 𝕜) • (boxPair β r Q U η).fst) (boxArr Q Φ η))
    (η : Ω) :
    ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_𝕜 =
      ((d η * ‖(boxPair β r Q U η).fst‖ ^ 2 : ℝ) : 𝕜) := by
  rw [boxPair_inner, boxCls, cls_eq_of_class (hΦ η)]
  let V := (boxPair β r Q U η).fst
  change ⟪(d η : 𝕜) • V, V⟫_𝕜 = ((d η * ‖V‖ ^ 2 : ℝ) : 𝕜)
  calc
    _ = (starRingEnd 𝕜) (d η : 𝕜) * ⟪V, V⟫_𝕜 :=
      inner_smul_left _ _ _
    _ = _ := by rw [RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_mul, RCLike.ofReal_pow]

end SigmaModel.FormCalc.NormDualTools
