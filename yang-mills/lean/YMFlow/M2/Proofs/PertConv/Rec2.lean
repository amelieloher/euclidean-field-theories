module

public import YMFlow.M2.Proofs.PertConv.Rec
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc25
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.pertconv, helper: the differences `D_k = F_{k+1} - F_k` and convergence (08:366-372)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- `‖(J_{k+1}^* - J_k^*)F‖_{ν'} ≤ 2Cb^{-k}B` through `J_∞` (l.scaling (iv)). -/
theorem jdiff_bound {p : BlockParams} {l : ℕ} {ν ν' C B : ℝ} {Kinf : Kern} (hb : 1 ≤ (p.b : ℝ))
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h4 : ∀ m : ℕ, ∀ F : Form N l, F.wnorm ν ≠ ⊤ →
      M2.ScalingAll.AbsConv (Jseq p m) F ∧ M2.ScalingAll.AbsConv (Jinf p Kinf) F ∧
        (formPullK (Jseq p m) F - formPullK (Jinf p Kinf) F).wnorm ν' ≤
          ENNReal.ofReal (C * ((p.b : ℝ)⁻¹) ^ m) * F.wnorm ν)
    (F : Form N l) (hF : F.wnorm ν ≤ ENNReal.ofReal B) (k : ℕ) :
    (formPullK (Jseq p (k + 1)) F - formPullK (Jseq p k) F).wnorm ν' ≤
      ENNReal.ofReal (2 * C * B * ((p.b : ℝ)⁻¹) ^ k) := by
  have hfin : F.wnorm ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF
  have e : formPullK (Jseq p (k + 1)) F - formPullK (Jseq p k) F =
      (formPullK (Jseq p (k + 1)) F - formPullK (Jinf p Kinf) F) -
        (formPullK (Jseq p k) F - formPullK (Jinf p Kinf) F) := by abel
  have hb0 : 0 ≤ (p.b : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have hb1 : (p.b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hpow : ((p.b : ℝ)⁻¹) ^ (k + 1) ≤ ((p.b : ℝ)⁻¹) ^ k := pow_le_pow_of_le_one hb0 hb1 (by omega)
  have t : ∀ m : ℕ, ((p.b : ℝ)⁻¹) ^ m ≤ ((p.b : ℝ)⁻¹) ^ k → ENNReal.ofReal (C * ((p.b : ℝ)⁻¹) ^ m) *
      F.wnorm ν ≤ ENNReal.ofReal (C * B * ((p.b : ℝ)⁻¹) ^ k) := fun m hm => by
    calc ENNReal.ofReal (C * ((p.b : ℝ)⁻¹) ^ m) * F.wnorm ν
        ≤ ENNReal.ofReal (C * ((p.b : ℝ)⁻¹) ^ k) * ENNReal.ofReal B := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [e]
  refine (Lib.OneStep.wnorm_sub_le _ _ ν').trans ((add_le_add (((h4 (k + 1) F hfin).2.2).trans (t _ hpow))
    (((h4 k F hfin).2.2).trans (t k le_rfl))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The identity of the remainder. -/
theorem rem_eq {p : BlockParams} {l : ℕ} (F Ft : ℕ → Form N l)
    (habs : ∀ m n, M2.ScalingAll.AbsConv (Jseq p m) (F n))
    (hrec : ∀ m, F (m + 1) = formPullK (Jseq p m) (F m) + Ft m) (k : ℕ) :
    (F (k + 1 + 1) - F (k + 1)) - formPullK (Jseq p (1 + k)) (F (k + 1) - F k) =
      (formPullK (Jseq p (k + 1)) (F k) - formPullK (Jseq p k) (F k)) + (Ft (k + 1) - Ft k) := by
  rw [add_comm 1 k, Lib.Misc.pull_sub (habs (k + 1) (k + 1)) (habs (k + 1) k), hrec (k + 1)]
  rw [hrec k]
  abel

/-- The bound of the inputs of the second recursion. -/
theorem stepB_inputs {p : BlockParams} {l : ℕ} {ν0 ν1 ν4 C4 B1 Ct ct : ℝ} {Kinf : Kern}
    (hb : 1 < (p.b : ℝ)) (hC4 : 0 ≤ C4) (hB1 : 0 ≤ B1) (hct : 0 < ct)
    (h4 : ∀ m : ℕ, ∀ F : Form N l, F.wnorm ν1 ≠ ⊤ →
      M2.ScalingAll.AbsConv (Jseq p m) F ∧ M2.ScalingAll.AbsConv (Jinf p Kinf) F ∧
        (formPullK (Jseq p m) F - formPullK (Jinf p Kinf) F).wnorm ν4 ≤
          ENNReal.ofReal (C4 * ((p.b : ℝ)⁻¹) ^ m) * F.wnorm ν1)
    (F Ft : ℕ → Form N l) (hF : ∀ m, (F m).wnorm ν1 ≤ ENNReal.ofReal B1) (hFt : GoodF ν0 Ct ct Ft)
    (R : ℕ → Form N l)
    (hR : ∀ k, R k = (formPullK (Jseq p (k + 1)) (F k) - formPullK (Jseq p k) (F k)) + (Ft (k + 1) - Ft k))
    (i : ℕ) :
    (shiftIn (F 1 - F 0) R i).wnorm (min (min ν4 ν0) ν1) ≤
      ENNReal.ofReal ((2 * B1 + (2 * C4 * B1 + Ct) * Real.exp (min (Real.log p.b) ct)) *
        Real.exp (-(min (Real.log p.b) ct * i))) := by
  set c2 := min (Real.log p.b) ct
  have hlog : 0 < Real.log p.b := Real.log_pos hb
  have hc2 : 0 < c2 := lt_min hlog hct
  have hX : 0 ≤ (2 * C4 * B1 + Ct) * Real.exp c2 := by
    have := hFt.1
    have : 0 ≤ 2 * C4 * B1 := by positivity
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  cases i with
  | zero =>
    refine (Lib.OneStep.wnorm_mono_Actions _ (min_le_right _ _)).trans ((Lib.OneStep.wnorm_sub_le _ _ _).trans ?_)
    refine (add_le_add (hF 1) (hF 0)).trans ?_
    rw [← ENNReal.ofReal_add hB1 hB1]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    linarith
  | succ k =>
    show (R k).wnorm _ ≤ _
    rw [hR k]
    refine (Lib.Taylor.wnorm_add_le _ _ _).trans (add_le_add ((Lib.OneStep.wnorm_mono_Actions _ ((min_le_left _ _).trans
      (min_le_left _ _))).trans (jdiff_bound hb.le hC4 hB1 h4 (F k) (hF k) k))
      ((Lib.OneStep.wnorm_mono_Actions _ ((min_le_left _ _).trans (min_le_right _ _))).trans (hFt.2.2 k (k + 1)
      (by omega))) |>.trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hFt.1 (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbk : ((p.b : ℝ)⁻¹) ^ k ≤ Real.exp (-(c2 * k)) := by
      rw [inv_pow_eq_exp (by linarith) k]
      exact Lib.Misc.exp_mono_le (min_le_left _ _) k
    have hck : Real.exp (-(ct * k)) ≤ Real.exp (-(c2 * k)) := Lib.Misc.exp_mono_le (min_le_right _ _) k
    have e1 : Real.exp c2 * Real.exp (-(c2 * ((k + 1 : ℕ) : ℝ))) = Real.exp (-(c2 * k)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hCt := hFt.1
    have h2 : 0 ≤ 2 * C4 * B1 := by positivity
    calc 2 * C4 * B1 * ((p.b : ℝ)⁻¹) ^ k + Ct * Real.exp (-(ct * k))
        ≤ 2 * C4 * B1 * Real.exp (-(c2 * k)) + Ct * Real.exp (-(c2 * k)) :=
          add_le_add (mul_le_mul_of_nonneg_left hbk h2) (mul_le_mul_of_nonneg_left hck hCt)
      _ = (2 * C4 * B1 + Ct) * Real.exp c2 * Real.exp (-(c2 * ((k + 1 : ℕ) : ℝ))) := by
          rw [mul_assoc _ (Real.exp c2), e1]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith

end YMFlow.M2.Proofs.PertConv
