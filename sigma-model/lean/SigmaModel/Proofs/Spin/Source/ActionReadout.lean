module

public import SigmaModel.Proofs.Spin.Source.JointInsertions
public import SigmaModel.Statements.Spin.Expansion

/-!
# Readout of the action expansion at fixed Gaussian displacement
L3472–L3477. The derivative of the joint ordered polynomial is taken in
both the fine translated direction and the coarse fixed-pole direction.
-/

public section

namespace SigmaModel.SpinSource

/-- Assemble the two coordinate arrays by a continuous linear map. -/
@[expose] noncomputable def jointArrayCLM {I J : Type} [Fintype I] [Fintype J] :
    ((I → ℝ) × (J → ℝ)) →L[ℝ] (I ⊕ J → ℝ) :=
  ContinuousLinearMap.pi fun i => Sum.elim
    (fun j : I => (ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ)))
    (fun j : J => (ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ))) i

theorem jointArrayCLM_apply {I J : Type} [Fintype I] [Fintype J]
    (z : (I → ℝ) × (J → ℝ)) :
    jointArrayCLM z = Sum.elim z.1 z.2 := by
  funext i
  cases i <;> rfl

/-- The supremum norm of the joint coordinate array. -/
theorem jointArray_norm_le {I J : Type} [Fintype I] [Fintype J]
    (z : (I → ℝ) × (J → ℝ)) :
    ‖Sum.elim z.1 z.2‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  cases i with
  | inl i => exact (norm_le_pi_norm z.1 i).trans (norm_fst_le z)
  | inr i => exact (norm_le_pi_norm z.2 i).trans (norm_snd_le z)

/-- The source expansion error in the paired chart bounds its value
and its derivative along the actual translated displacement. -/
theorem action_expansion_direction {I J : Type} [Fintype I] [Fintype J]
    (W : ((I → ℝ) × (J → ℝ)) → ℝ) (hW : Differentiable ℝ W)
    (D₂ : (Fin 2 → I ⊕ J) → ℝ) (D₄ : (Fin 4 → I ⊕ J) → ℝ)
    (g ε : ℝ) (z h : I → ℝ) (w v : J → ℝ)
    (herr : ‖W (z,w) - g ^ 2 * (spinWickEval D₂ (Sum.elim z w) +
      spinWickEval D₄ (Sum.elim z w))‖ +
      ‖fderiv ℝ (fun q : (I → ℝ) × (J → ℝ) => W q -
        g ^ 2 * (spinWickEval D₂ (Sum.elim q.1 q.2) +
          spinWickEval D₄ (Sum.elim q.1 q.2))) (z,w)‖ ≤ ε) :
    |W (z,w) - g ^ 2 * (spinWickEval D₂ (Sum.elim z w) +
      spinWickEval D₄ (Sum.elim z w))| ≤ ε ∧
    |fderiv ℝ W (z,w) (h,v) - g ^ 2 *
      (fderiv ℝ (spinWickEval D₂) (Sum.elim z w) (Sum.elim h v) +
       fderiv ℝ (spinWickEval D₄) (Sum.elim z w) (Sum.elim h v))| ≤
      ε * ‖(h,v)‖ := by
  let L : ((I → ℝ) × (J → ℝ)) →L[ℝ] (I ⊕ J → ℝ) := jointArrayCLM
  let a := fun z => spinWickEval D₂ z + spinWickEval D₄ z
  have ha : Differentiable ℝ a := by unfold a spinWickEval; fun_prop
  let e := fun q : (I → ℝ) × (J → ℝ) => W q - g ^ 2 * a (L q)
  have he : fderiv ℝ e (z,w) (h,v) =
      fderiv ℝ W (z,w) (h,v) - g ^ 2 *
        (fderiv ℝ (spinWickEval D₂) (Sum.elim z w) (Sum.elim h v) +
         fderiv ℝ (spinWickEval D₄) (Sum.elim z w) (Sum.elim h v)) := by
    change fderiv ℝ (W - fun q => g ^ 2 * (a ∘ L) q) (z,w) (h,v) = _
    rw [fderiv_sub (hW _) (((ha.comp L.differentiable).const_mul _).differentiableAt),
      fderiv_const_mul ((ha.comp L.differentiable).differentiableAt)]
    rw [fderiv_comp (z,w) (ha.differentiableAt) L.differentiableAt,
      ContinuousLinearMap.fderiv]
    simp only [sub_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply, L, jointArrayCLM_apply]
    have h₂ : Differentiable ℝ (spinWickEval D₂) := by unfold spinWickEval; fun_prop
    have h₄ : Differentiable ℝ (spinWickEval D₄) := by unfold spinWickEval; fun_prop
    rw [show a = spinWickEval D₂ + spinWickEval D₄ from rfl,
      fderiv_add (h₂ _) (h₄ _)]
    rfl
  have heq : e = fun q => W q - g ^ 2 * (spinWickEval D₂ (Sum.elim q.1 q.2) +
      spinWickEval D₄ (Sum.elim q.1 q.2)) := by
    funext q
    simp only [e, a, L, jointArrayCLM_apply]
  have herr' : ‖e (z,w)‖ + ‖fderiv ℝ e (z,w)‖ ≤ ε := by
    rw [heq]
    exact herr
  constructor
  · rw [← Real.norm_eq_abs]
    change ‖(fun q : (I → ℝ) × (J → ℝ) => W q -
      g ^ 2 * (spinWickEval D₂ (Sum.elim q.1 q.2) +
        spinWickEval D₄ (Sum.elim q.1 q.2))) (z,w)‖ ≤ _
    rw [← heq]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans herr'
  · rw [← he, ← Real.norm_eq_abs]
    exact ((fderiv ℝ e (z,w)).le_opNorm (h,v)).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans herr')
        (norm_nonneg _))

end SigmaModel.SpinSource
