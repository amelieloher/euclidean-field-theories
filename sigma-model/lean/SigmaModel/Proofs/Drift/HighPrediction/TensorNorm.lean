module

public import SigmaModel.Statements.Drift.Ward

/-!
# Entry norm lemmas for `DriftHighPrediction`

L2275 and L2360–L2363. Bounding entries and taking the weighted supremum
are used for the plane and the compatible quotients.
-/

public section

namespace SigmaModel.DriftHighPrediction

noncomputable section

open scoped ENNReal

def tupleDiameter {X : Type} (dist : X → X → ℝ) {m : ℕ} (I : Fin m → X) :=
  ⨆ (a : Fin m) (b : Fin m), dist (I a) (I b)

theorem dist_le_tupleDiameter {X : Type} {dist : X → X → ℝ} {m : ℕ}
    (I : Fin m → X) (a b : Fin m) : dist (I a) (I b) ≤ tupleDiameter dist I := by
  unfold tupleDiameter
  exact (le_ciSup (Finite.bddAbove_range (fun j => dist (I a) (I j))) b).trans
    (le_ciSup (Finite.bddAbove_range (fun i => ⨆ j, dist (I i) (I j))) a)

theorem tupleDiameter_le {X : Type} {dist : X → X → ℝ} {m : ℕ} [Nonempty (Fin m)]
    (I : Fin m → X) {D : ℝ} (h : ∀ a b, dist (I a) (I b) ≤ D) :
    tupleDiameter dist I ≤ D :=
  ciSup_le fun a => ciSup_le (h a)

theorem entry_le {d m : ℕ} {X : Type} {dist : X → X → ℝ} {h : ℝ}
    {T : DriftTensor d X m} (hT : driftTensorNorm dist h T ≠ ∞)
    (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
    |T I w| ≤ (driftTensorNorm dist h T).toReal * Real.exp (-h * tupleDiameter dist I) := by
  have he : ENNReal.ofReal (Real.exp (h * tupleDiameter dist I) * |T I w|) ≤
      driftTensorNorm dist h T :=
    le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
  have hr := (ENNReal.ofReal_le_iff_le_toReal hT).mp he
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hr

theorem norm_le_of_entry_le {d m : ℕ} {X : Type} {dist : X → X → ℝ} {h B : ℝ}
    {T : DriftTensor d X m}
    (hT : ∀ I w, (∀ i, ‖w i‖ ≤ 1) → |T I w| ≤ B * Real.exp (-h * tupleDiameter dist I)) :
    driftTensorNorm dist h T ≤ ENNReal.ofReal B := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  rw [show (⨆ (a : Fin m) (b : Fin m), dist (I a) (I b)) = tupleDiameter dist I from rfl,
    mul_comm, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  exact hT I w hw

theorem norm_ne_top_of_finite {d m : ℕ} {X : Type} [Fintype X] (dist : X → X → ℝ) (h : ℝ)
    {T : DriftTensor d X m}
    (hm : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) : driftTensorNorm dist h T ≠ ∞ := by
  classical
  choose A hA using hm
  let R := ∑ I : Fin m → X, Real.exp (h * tupleDiameter dist I) * ‖A I‖
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (norm_le_of_entry_le (B := R) ?_)
  intro I w hw
  rw [hA, ← Real.norm_eq_abs]
  refine ((A I).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_)
  · calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hw i)
      _ = 1 := Finset.prod_const_one
  · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact Finset.single_le_sum
      (f := fun j => Real.exp (h * tupleDiameter dist j) * ‖A j‖)
      (fun j _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg (A j))) (Finset.mem_univ I)

end

end SigmaModel.DriftHighPrediction
