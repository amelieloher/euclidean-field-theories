module

public import SigmaModel.Proofs.Spin.ActionExpansion.Error
public import SigmaModel.Proofs.Spin.ActionExpansion.Coefficients
import Mathlib.Tactic.Ring

/-!
# Removing output-only terms in SpinActionExpansion

The action at L3472–L3477 is taken modulo its value at zero input. The operation
deletes exactly the ordered monomials supported entirely on the output.
-/

@[expose] public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

/-- Set the fine coordinates to zero and retain the coarse coordinates. -/
def zeroInput : (I ⊕ J → ℝ) →L[ℝ] (I ⊕ J → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0) (fun j => ContinuousLinearMap.proj (.inr j)))

omit [Fintype I] [Fintype J] in
theorem zeroInput_apply (z : I ⊕ J → ℝ) :
    zeroInput z = Sum.elim (fun _ => 0) (z ∘ Sum.inr) := by
  funext i
  cases i <;> simp [zeroInput]

theorem zeroInput_norm_le : ‖(zeroInput : (I ⊕ J → ℝ) →L[ℝ] (I ⊕ J → ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (f := zeroInput (I := I) (J := J))
    (M := 1) zero_le_one fun z => ?_
  rw [one_mul, zeroInput_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => ?_
  cases i
  · simp
  · exact norm_le_pi_norm z _

/-- Coefficients with at least one fine leg. -/
def inputCoefficients (a : (Fin m → I ⊕ J) → ℝ) (v : Fin m → I ⊕ J) : ℝ :=
  open Classical in
  if ∃ k i, v k = Sum.inl i then a v else 0

theorem incident_inputCoefficients_le (a : (Fin m → I ⊕ J) → ℝ)
    (d : I ⊕ J → I ⊕ J → ℝ) (η : ℝ) (i : I ⊕ J) :
    spinWickIncident d η i (inputCoefficients a) ≤ spinWickIncident d η i a := by
  classical
  unfold spinWickIncident
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  by_cases h : ∃ k j, v k = Sum.inl j
  · simp [inputCoefficients, h]
  · simp [inputCoefficients, h]

theorem eval_inputCoefficients (a : (Fin m → I ⊕ J) → ℝ) (z : I ⊕ J → ℝ) :
    spinWickEval (inputCoefficients a) z = spinWickEval a z - spinWickEval a (zeroInput z) := by
  classical
  simp only [spinWickEval, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : ∃ k i, v k = Sum.inl i
  · rw [inputCoefficients, ite_eq_left h]
    obtain ⟨k, i, hi⟩ := h
    have hz : ∏ j, zeroInput z (v j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [zeroInput_apply, hi]
    rw [hz, mul_zero, sub_zero]
  · rw [inputCoefficients, ite_eq_right h, zero_mul]
    have he (k : Fin m) : zeroInput z (v k) = z (v k) := by
      rcases eq : v k with i | j
      · exact (h ⟨k, i, eq⟩).elim
      · simp [zeroInput_apply]
    simp only [he, sub_self]

theorem reduce_error {f : (I ⊕ J → ℝ) → ℝ} (z : I ⊕ J → ℝ) (s C : ℝ)
    (a₂ : (Fin 2 → I ⊕ J) → ℝ) (a₄ : (Fin 4 → I ⊕ J) → ℝ)
    (h : let err := fun y => f y - s * (spinWickEval a₂ y + spinWickEval a₄ y)
      ErrorLe err z C ∧ ErrorLe err (zeroInput z) C) :
    ErrorLe
      (fun y => f y - f (zeroInput y) -
        s * (spinWickEval (inputCoefficients a₂) y + spinWickEval (inputCoefficients a₄) y))
      z (2 * C) := by
  let err := fun y => f y - s * (spinWickEval a₂ y + spinWickEval a₄ y)
  let P : (I ⊕ J → ℝ) →L[ℝ] (I ⊕ J → ℝ) := zeroInput
  have hcomp : ErrorLe (err ∘ P) z C :=
    ErrorLe.comp P (zeroInput_norm_le (I := I) (J := J)) h.2
  have he := ErrorLe.sub h.1 hcomp
  rw [two_mul]
  have hfun : (fun y => f y - f (zeroInput y) -
    s * (spinWickEval (inputCoefficients a₂) y + spinWickEval (inputCoefficients a₄) y)) =
      fun y => err y - (err ∘ P) y := by
    funext y
    simp only [eval_inputCoefficients, Function.comp_apply, err, P]
    ring
  rw [hfun]
  exact he

/-- The coordinate array of a pair of input and output fields. -/
def jointArray : ((I → ℝ) × (J → ℝ)) →L[ℝ] (I ⊕ J → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)))

omit [Fintype I] [Fintype J] in
theorem jointArray_apply (p : (I → ℝ) × (J → ℝ)) :
    jointArray p = Sum.elim p.1 p.2 := by
  funext i
  cases i <;> simp [jointArray]

theorem jointArray_norm_le :
    ‖(jointArray : ((I → ℝ) × (J → ℝ)) →L[ℝ] (I ⊕ J → ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (f := jointArray (I := I) (J := J))
    (M := 1) zero_le_one fun p => ?_
  rw [one_mul, jointArray_apply]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
  intro i
  cases i with
  | inl i => exact (norm_le_pi_norm p.1 i).trans (le_max_left _ _)
  | inr j => exact (norm_le_pi_norm p.2 j).trans (le_max_right _ _)

end

end SigmaModel.SpinActionExpansion
