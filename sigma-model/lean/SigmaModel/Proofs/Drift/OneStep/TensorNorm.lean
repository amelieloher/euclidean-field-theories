module

public import SigmaModel.Defs.Drift.Map

/-!
# Entry-norm estimates used in the triangular comparison

The estimates at L2414 and L2420 combine the diagonal and the lower
terms in the common weighted entry norm.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

/-- Subadditivity of the weighted entry norm. -/
theorem tensorNorm_add_le {d m : ℕ} {X : Type} (dist : X → X → ℝ) (h : ℝ)
    (T T' : DriftTensor d X m) :
    driftTensorNorm dist h (T + T') ≤ driftTensorNorm dist h T + driftTensorNorm dist h T' := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  let E := Real.exp (h * ⨆ i : Fin m, ⨆ j : Fin m, dist (I i) (I j))
  change ENNReal.ofReal (E * |T I w + T' I w|) ≤ _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_add_le _ _)
    (Real.exp_nonneg _))).trans ?_
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))
    (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))

/-- The zero tensor has zero weighted entry norm. -/
@[simp] theorem tensorNorm_zero {d m : ℕ} {X : Type} (dist : X → X → ℝ) (h : ℝ) :
    driftTensorNorm dist h (0 : DriftTensor d X m) = 0 := by
  simp [driftTensorNorm]

/-- The entry norm is monotone in the rate when the distance is nonnegative
and there is at least one argument. -/
theorem tensorNorm_rate_mono {d m : ℕ} {X : Type} (dist : X → X → ℝ)
    (hd : ∀ x y, 0 ≤ dist x y) (hm : 0 < m) {a b : ℝ} (hab : a ≤ b)
    (T : DriftTensor d X m) :
    driftTensorNorm dist a T ≤ driftTensorNorm dist b T := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  let D := ⨆ (i : Fin m) (j : Fin m), dist (I i) (I j)
  let i : Fin m := ⟨0, hm⟩
  have h₁ : dist (I i) (I i) ≤ ⨆ j : Fin m, dist (I i) (I j) :=
    le_ciSup (Set.finite_range (fun j : Fin m => dist (I i) (I j))).bddAbove i
  have h₂ : (⨆ j : Fin m, dist (I i) (I j)) ≤ D :=
    le_ciSup (Set.finite_range
      (fun a : Fin m => ⨆ j : Fin m, dist (I a) (I j))).bddAbove i
  have hD := (hd (I i) (I i)).trans (h₁.trans h₂)
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hD)) (abs_nonneg _)

/-- Pointwise subtraction preserves locality. -/
theorem tensor_sub_local {d m : ℕ} {h : ℝ} {T T' : DriftTensor d Lattice m}
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T') :
    IsDriftTensor h (T - T') := by
  let r := fun x y : Lattice => euclNorm (y - x)
  have hnorm : driftTensorNorm r h (T - T') ≤ driftTensorNorm r h T + driftTensorNorm r h T' := by
    refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
    let E := Real.exp (h * ⨆ i : Fin m, ⨆ j : Fin m, r (I i) (I j))
    change ENNReal.ofReal (E * |T I w - T' I w|) ≤ _
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_sub _ _)
      (Real.exp_nonneg _))).trans ?_
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))
      (le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))
  refine ⟨hnorm.trans_lt (ENNReal.add_lt_top.mpr ⟨hT.1, hT'.1⟩), ?_, ?_⟩
  · intro I
    obtain ⟨A, hA⟩ := hT.2.1 I
    obtain ⟨A', hA'⟩ := hT'.2.1 I
    exact ⟨A - A', fun w => by simp only [Pi.sub_apply, hA, hA',
      sub_apply]⟩
  · intro x I w
    exact congrArg₂ (· - ·) (hT.2.2 x I w) (hT'.2.2 x I w)

end SigmaModel.DriftMapOneStepBounds
