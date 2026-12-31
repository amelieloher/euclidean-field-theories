module

public import SigmaModel.Proofs.Grad.StripMass.Push

/-!
# The strip hypotheses as fold data
The hypotheses `GradStripInput` (P2:L3254–3262) give exponential bounds of both incoming
weights and, on each grid, the data of the fold of the plane push. Used by `GradStripFold`
and `GradStripMass`.
-/

public section

namespace SigmaModel.GradStripFold

open Compact SigmaModel.Grad SigmaModel.Pred

theorem cutWeight_nonneg (R : ℕ) (x : Lattice) : 0 ≤ gradCutWeight R x := by
  unfold gradCutWeight
  positivity

theorem cutWeight_le_one (R : ℕ) (x : Lattice) : gradCutWeight R x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)

variable {g gb : Grid} {φ : ℝ → ℝ} {K Kb C Cb W Wb : Lattice → Lattice → ℝ}
  {a B A D α rate aW BW Bp s : ℝ}

/-- The incoming weight is close to the reference weight, without the small factor. -/
theorem weight_near (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s)
    (x y : Lattice) :
    |W x y - Wb x y| ≤ gradCutWeight g.fine x * Real.exp (-s * stepNorm (x - y)) := by
  obtain ⟨-, -, -, -, hg, -, -, -, -, -, -, -, -, -, -, hnear⟩ := h
  have hL : 1 ≤ g.L := by have := hg.1.2.1; omega
  have hε : (g.L : ℝ) ^ (-(1/4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by norm_num)
  refine (hnear x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact mul_le_of_le_one_left (cutWeight_nonneg _ _) hε

theorem reference_decay (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s)
    (x y : Lattice) : |Wb x y| ≤ BW * Real.exp (-aW * stepNorm (x - y)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrow, -⟩ := h
  have hb : Real.exp (aW * stepNorm (x - y)) * |Wb x y| ≤ BW :=
    ((hrow x).1.le_tsum y fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans
      (hrow x).2
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hb

theorem weight_decay (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s)
    (x y : Lattice) : |W x y| ≤ (BW + 1) * Real.exp (-min s aW * stepNorm (x - y)) := by
  have hBW : 0 ≤ BW :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (reference_decay h 0 0)) (Real.exp_pos _)
  have h1 : |W x y - Wb x y| ≤ Real.exp (-min s aW * stepNorm (x - y)) := by
    refine (weight_near h x y).trans ((mul_le_of_le_one_left (Real.exp_pos _).le
      (cutWeight_le_one _ _)).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)
  have h2 : |Wb x y| ≤ BW * Real.exp (-min s aW * stepNorm (x - y)) := by
    refine (reference_decay h x y).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hBW)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  have h3 := abs_add_le (W x y - Wb x y) (Wb x y)
  rw [sub_add_cancel] at h3
  linarith

/-- The pointwise bound of the lifted prediction. -/
theorem prediction_decay {g : Grid} {φ : ℝ → ℝ} {C : Lattice → Lattice → ℝ} {a B : ℝ}
    (h : PlanePredictionBound g φ C a B) (x Y : Lattice) :
    |g.liftP φ C x Y| ≤ B * Real.exp (-a * stepNorm (g.liftIndex x - Y)) :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans (h x Y 0)

theorem cut_data (ha : 0 < a) (hs : 0 < s) (haW : 0 < aW)
    (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s) :
    PushData g (g.liftP φ C) W := by
  have hw := weight_decay h
  obtain ⟨-, -, -, -, hg, -, -, -, -, -, hW, -⟩ := h
  obtain ⟨hleg, -, hC, -, -, -, hpred, -⟩ := hg
  exact
    { legal := hleg
      shift := GradIrregularWeights.liftP_shift g φ C hC
      periodic := hW
      decayP := ⟨a, B, ha, prediction_decay hpred⟩
      decayW := ⟨min s aW, BW + 1, lt_min hs haW, hw⟩ }

theorem reference_data (ha : 0 < a) (haW : 0 < aW)
    (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s) :
    PushData gb (gb.liftP φ Cb) Wb := by
  have hw := reference_decay h
  obtain ⟨-, -, -, -, -, hg, -, -, -, -, -, hW, -⟩ := h
  obtain ⟨hleg, -, hC, -, -, -, hpred, -⟩ := hg
  exact
    { legal := hleg
      shift := GradIrregularWeights.liftP_shift gb φ Cb hC
      periodic := fun x y z => hW x y _
      decayP := ⟨a, B, ha, prediction_decay hpred⟩
      decayW := ⟨aW, BW, haW, hw⟩ }

end SigmaModel.GradStripFold

end
