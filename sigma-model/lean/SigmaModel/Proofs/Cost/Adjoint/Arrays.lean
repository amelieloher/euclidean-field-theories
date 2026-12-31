module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing

/-! Zero extension of the arrays of conditional tests (L4753, L4923–L4926, L4940). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostAdjoint

open FormCalc

variable {ι : Type*} [Fintype ι] {n p : ℕ} (Q : Finset ι)

/-- Inclusion of the component labels of forms on a finite subset. -/
@[expose] def idxIn : Idx Q n p ↪ Idx ι n p :=
  ⟨fun I k => ((I k).1.val, (I k).2), by
    intro I J h
    funext k
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun h k)))
      (congrArg (fun a : ι × Fin n => a.2) (congrFun h k))⟩

/-- Extension by zero of arrays on a finite subset, in an arbitrary degree. -/
noncomputable def extendArray (A : Idx Q n p → ℝ) : Idx ι n p → ℝ :=
  Function.extend (idxIn Q) A 0

omit [Fintype ι] in
theorem extendArray_apply (A : Idx Q n p → ℝ) (I : Idx Q n p) :
    extendArray Q A (idxIn Q I) = A I :=
  (idxIn Q).injective.extend_apply _ _ _

omit [Fintype ι] in
theorem measurable_extendArray : Measurable (extendArray Q : (Idx Q n p → ℝ) → _) := by
  classical
  apply Measurable.of_eval
  intro I
  by_cases h : I ∈ Set.range (idxIn Q : Idx Q n p ↪ Idx ι n p)
  · obtain ⟨J, rfl⟩ := h
    simp only [extendArray_apply]
    exact measurable_pi_apply J
  · have he : (fun A : Idx Q n p → ℝ => extendArray Q A I) = fun _ => 0 := by
      funext A
      exact Function.extend_apply' A (fun _ : Idx ι n p => 0) I h
    rw [he]
    exact measurable_const

theorem norm_extendArray (A : Idx Q n p → ℝ) : ‖arr (extendArray Q A)‖ = ‖arr A‖ := by
  classical
  have hsq : ‖arr (extendArray Q A)‖ ^ 2 = ‖arr A‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    calc
      _ = ∑ I ∈ Finset.univ.map (idxIn Q), ‖arr (extendArray Q A) I‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro I _ hI
        have h : I ∉ Set.range (idxIn Q : Idx Q n p ↪ Idx ι n p) := by
          rintro ⟨J, rfl⟩
          exact hI (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, rfl⟩)
        change ‖((Real.sqrt (p.factorial : ℝ))⁻¹ : ℝ) * extendArray Q A I‖ ^ 2 = 0
        rw [show extendArray Q A I = 0 from
          Function.extend_apply' A (fun _ : Idx ι n p => 0) I h]
        simp
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro I _
        change ‖((Real.sqrt (p.factorial : ℝ))⁻¹ : ℝ) *
          extendArray Q A (idxIn Q I)‖ ^ 2 = _
        rw [extendArray_apply]
        rfl
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.ge)

end SigmaModel.CostAdjoint
