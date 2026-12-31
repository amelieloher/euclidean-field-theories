module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.FibreProjection
public import SigmaModel.Proofs.FormCalc.NormDual.Test
public import SigmaModel.Proofs.FieldLimit.CellSum.Energy

/-! FieldLiftLocal, L8024–L8033: global representatives of cell gradient projections. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open FormCalc Bg FormCalc.NormDualTools

variable {n R : ℕ} [NeZero R]

local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

omit [NeZero R] in
/-- A cell projection has an exterior-compatible global representative, zero off the cell. -/
theorem cellProjection_representative (hn : 0 < n) (β : ℝ) (Z : Finset (Site R R))
    (U : Field) (hU : Measurable U) :
    ∃ V : Field, Measurable V ∧ (∀ q x, x ∉ Z → ∀ i, V q (fun _ => (x,i)) = 0) ∧
      ∀ η, IsClass (pointProjection β Z U η) (boxArr Z V η) := by
  classical
  let X := Config {x : Site R R // x ∉ Z} n
  obtain ⟨κ, hκ, hk⟩ := CondLawKernel.proof n R R hn β Z
  let join (z : X × Config Z n) : Ω :=
    fun x => if h : x ∈ Z then z.2 ⟨x,h⟩ else z.1 ⟨x,h⟩
  have hj : Measurable join := by
    apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ Z
    · simp only [join, hx, dite_true]
      exact (measurable_pi_apply (⟨x,hx⟩ : Z)).comp measurable_snd
    · simp only [join, hx, dite_false]
      exact (measurable_pi_apply (⟨x,hx⟩ : {x // x ∉ Z})).comp measurable_fst
  let W (z : X × Config Z n) : Idx Z n 1 → ℝ := fun I => U (join z) (boxIndex Z I)
  have hW : Measurable W := Measurable.of_eval fun I =>
    (measurable_pi_apply (boxIndex Z I)).comp (hU.comp hj)
  obtain ⟨Y, hY, hrep⟩ := gradientProjection_representative κ (fun _ => inferInstance) W hW
  let V : Field := fun q I =>
    if h : (I 0).1 ∈ Z then
      Y (exterior Z q, Z.restrict q) (fun _ => (⟨(I 0).1,h⟩, (I 0).2))
    else 0
  have hV : Measurable V := by
    apply Measurable.of_eval
    intro I
    by_cases h : (I 0).1 ∈ Z
    · have hh := (measurable_pi_apply (fun _ : Fin 1 => (⟨(I 0).1,h⟩, (I 0).2))).comp
        (hY.comp (measurable_exterior.prodMk (Finset.measurable_restrict Z)))
      simp only [V, h, dite_true]
      exact hh
    · simp [V, h]
  refine ⟨V, hV, fun q x hx i => by simp [V,hx], fun η => ?_⟩
  have hW' : (fun q => W (exterior Z η,q)) = boxArr Z U η := by
    funext q I
    have h : join (exterior Z η,q) = glue Z q η := by
      funext x
      by_cases hx : x ∈ Z <;> simp [join, exterior, glue, hx]
    simp only [W, h, boxArr]
    rfl
  have hV' : boxArr Z V η = fun q => Y (exterior Z η,q) := by
    funext q I
    have he : (fun _ : Fin 1 => ((I 0).1,(I 0).2)) = I := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    simp only [boxArr, V, (I 0).1.property, dite_true,
      exterior_glue, restrict_glue, he]
  rw [hV']
  have hr := hrep (exterior Z η)
  rw [hW'] at hr
  -- Transport the class across the equality of the conditional laws.
  let P (ν : Measure (Config Z n)) : Prop :=
    letI : CompleteSpace (pointGradientSpan ν) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    IsClass ((pointGradientSpan ν).starProjection (cls ν (boxArr Z U η)))
      (fun q => Y (exterior Z η,q))
  have he : P (κ (exterior Z η)) = P (condLaw β Z η) := congrArg P (hk η)
  exact he.mp hr

/-- Global square integrability of the representative follows from the
conditional projection contraction. -/
theorem cellProjection_memLp (hn : 0 < n) (β : ℝ) (Z : Finset (Site R R))
    (U V : Field) (hU : Measurable U) (hV : Measurable V)
    (hU₂ : MemLp (localArray Z U) 2 (torusLaw β R R n))
    (hrep : ∀ η, IsClass (pointProjection β Z U η) (boxArr Z V η)) :
    MemLp (localArray Z V) 2 (torusLaw β R R n) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  have hμ := (TorusDisintegration.proof n hn β R R).2 Z
  have he := localArray_sq_eq hn hμ V hV (fun η => pointProjection β Z U η) hrep
  have hb : (∫⁻ η, ENNReal.ofReal (‖pointProjection β Z U η‖ ^ 2) ∂μ) ≤
      ∫⁻ q, ENNReal.ofReal (‖localArray Z U q‖ ^ 2) ∂μ := by
    rw [← CostAdjoint.lintegral_cond Z hn hμ _
      ((localArray_measurable U hU).norm.pow_const 2).ennreal_ofReal]
    apply lintegral_mono
    intro η
    have hbound : ‖pointProjection β Z U η‖ ≤ ‖boxCls β Z U η‖ := by
      let S := pointGradientSpan (condLaw β Z η)
      let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      exact S.norm_starProjection_apply_le (boxCls β Z U η)
    have hcon : ENNReal.ofReal (‖boxCls β Z U η‖ ^ 2) ≤
        eLpNorm (fun q => arr (boxArr Z U η q)) 2 (condLaw β Z η) ^ 2 := by
      unfold boxCls cls
      split
      · rename_i h
        have hle := (formSpace ℝ (condLaw β Z η) 1).norm_orthogonalProjectionOnto_apply_le
          (h.toLp _)
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
        -- The bound follows by the norm formula for the raw L² class.
        have hraw : ENNReal.ofReal ‖h.toLp _‖ =
            eLpNorm (fun q => arr (boxArr Z U η q)) 2 (condLaw β Z η) :=
          (ofReal_norm _).trans ((Lp.enorm_def _).trans (eLpNorm_congr_ae h.coeFn_toLp))
        rw [← hraw]
        exact ENNReal.pow_le_pow_left (ENNReal.ofReal_le_ofReal hle)
      · simp
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hbound 2)).trans
      (hcon.trans_eq ?_)
    exact CostAdjoint.eLpNorm_two_sq
      ((localArray_measurable U hU).comp (continuous_glue Z η).measurable).aestronglyMeasurable
  rw [← CostAdjoint.eLpNorm_two_sq (localArray_measurable U hU).aestronglyMeasurable] at hb
  have hfin := (he.trans_le hb).trans_lt (ENNReal.pow_lt_top hU₂.eLpNorm_lt_top)
  change eLpNorm (localArray Z V) 2 μ < ⊤
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hfin
  exact lt_irrefl _ hfin

end SigmaModel.FieldLiftLocalAux
