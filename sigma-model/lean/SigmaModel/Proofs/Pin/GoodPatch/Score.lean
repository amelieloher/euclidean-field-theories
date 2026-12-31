module

public import SigmaModel.Defs.Pin.Local
public import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreDerivative
public import SigmaModel.Proofs.Lift.Growth.WordBounds

/-! The score-gap contraction in PinGoodPatchResidual, L4553–L4557. -/

public section

open scoped Matrix
namespace SigmaModel.PinGoodPatch

open Bg

variable {G : Type} [Fintype G] {n : ℕ}

/-- A change of input action enters the divergence only by contraction with the score gap. -/
theorem div_score_gap (U A B : Config G n → ℝ)
    (hU : PinSmooth U) (hA : PinSmooth A) (hB : PinSmooth B)
    (T : Config G n → Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (q : Config G n) :
    pinDiv (fun r => U r + B r) T q - pinDiv (fun r => A r + B r) T q =
      pinInsert (fun a => liftBasisDeriv a (fun r => U r - A r) q) (T q) := by
  obtain ⟨u, hu, hutr⟩ := hU
  obtain ⟨a, ha, hatr⟩ := hA
  obtain ⟨b, hb, hbtr⟩ := hB
  have h (j : LiftLabel G n) :
      liftBasisDeriv j (fun r => U r + B r) q -
        liftBasisDeriv j (fun r => A r + B r) q =
      liftBasisDeriv j (fun r => U r - A r) q := by
    rw [LiftUncut.basis_deriv j _ (u + b) q
      ((hu.add hb).differentiable (by simp)).differentiableAt
      (fun r => by simp [Pi.add_apply, hutr, hbtr]),
      LiftUncut.basis_deriv j _ (a + b) q
        ((ha.add hb).differentiable (by simp)).differentiableAt
        (fun r => by simp [Pi.add_apply, hatr, hbtr]),
      LiftUncut.basis_deriv j _ (u - a) q
        ((hu.sub ha).differentiable (by simp)).differentiableAt
        (fun r => by simp [Pi.sub_apply, hutr, hatr])]
    rw [fderiv_add (hu.differentiable (by simp)).differentiableAt
      (hb.differentiable (by simp)).differentiableAt,
      fderiv_add (ha.differentiable (by simp)).differentiableAt
      (hb.differentiable (by simp)).differentiableAt,
      fderiv_sub (hu.differentiable (by simp)).differentiableAt
      (ha.differentiable (by simp)).differentiableAt]
    simp
  funext j
  simp only [Pi.sub_apply, pinDiv, liftDiv, pinInsert, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← h k]
  ring

/-- The physical contraction is bounded by a dimension-only multiple of the block norms. -/
theorem contraction_le (q : Config G n)
    (s : LiftLabel G n → ℝ) (T : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (x : G) :
    ‖liftGenerator (pinInsert s T) x (q x)‖ ≤
      (Fintype.card (RotPlane n) : ℝ)^2 *
        ∑ y, ‖pinBlock T y x‖ * ‖liftAtSite s y‖ := by
  classical
  simp only [liftGenerator, _root_.sum_apply, _root_.smul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hentry (y : G) (α β : RotPlane n) :
      ‖s (y, α) * T (y, α) (x, β)‖ ≤ ‖pinBlock T y x‖ * ‖liftAtSite s y‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (PiLp.norm_apply_le (pinBlock T y x) (α, β))
      (PiLp.norm_apply_le (liftAtSite s y) α) (norm_nonneg _) (norm_nonneg _)
  have hterm (β : RotPlane n) :
      ‖pinInsert s T (x, β) • planeGenerator β (q x)‖ ≤
        (Fintype.card (RotPlane n) : ℝ) *
          ∑ y, ‖pinBlock T y x‖ * ‖liftAtSite s y‖ := by
    rw [norm_smul]
    have hgen : ‖planeGenerator β (q x)‖ ≤ 1 := by
      exact ((planeGenerator β).le_opNorm _).trans
        (by simpa using (LiftGrowth.plane_unit β).2)
    refine (mul_le_of_le_one_right (norm_nonneg _) hgen).trans ?_
    unfold pinInsert
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ y, ∑ α : RotPlane n, ‖s (y, α) * T (y, α) (x, β)‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ y : G, ∑ _ : RotPlane n, ‖pinBlock T y x‖ * ‖liftAtSite s y‖ :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun α _ => hentry y α β
      _ = _ := by simp [← Finset.mul_sum]
  calc
    _ ≤ ∑ _ : RotPlane n, (Fintype.card (RotPlane n) : ℝ) *
        ∑ y, ‖pinBlock T y x‖ * ‖liftAtSite s y‖ :=
      Finset.sum_le_sum fun β _ => hterm β
    _ = _ := by simp; ring

omit [Fintype G] in
private theorem physical_sub_le (a b : LiftLabel G n → ℝ) (x : G) (v : Amb n) :
    ‖liftGenerator (a-b) x v‖ ≤ ‖liftGenerator a x v‖ + ‖liftGenerator b x v‖ := by
  have hg : liftGenerator (a - b) x = liftGenerator a x - liftGenerator b x := by
    simp only [liftGenerator, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    exact sub_smul (a (x, τ)) (b (x, τ)) (planeGenerator τ)
  rw [hg, _root_.sub_apply]
  exact norm_sub_le _ _

/-- The norm comparison when the divergence changes by a score contraction. -/
theorem residual_change_of_div (F u v s : LiftLabel G n → ℝ)
    (T : Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (q : Config G n) (x : G) (hg : u - v = pinInsert s T) :
    ‖liftGenerator (F - u) x (q x)‖ ≤ ‖liftGenerator (F - v) x (q x)‖ +
      (Fintype.card (RotPlane n) : ℝ)^2 *
        ∑ y, ‖pinBlock T y x‖ * ‖liftAtSite s y‖ := by
  have he : F - u = (F - v) - pinInsert s T := by rw [← hg]; abel
  rw [he]
  calc
    _ ≤ ‖liftGenerator (F - v) x (q x)‖ + ‖liftGenerator (pinInsert s T) x (q x)‖ :=
      physical_sub_le (F - v) (pinInsert s T) x (q x)
    _ ≤ _ := by
      apply add_le_add_right
      exact contraction_le q s T x

/-- The norm of the residual changes by at most the block-score contraction. -/
theorem residual_change (U A B : Config G n → ℝ)
    (hU : PinSmooth U) (hA : PinSmooth A) (hB : PinSmooth B)
    (T : Config G n → Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (F : LiftLabel G n → ℝ) (q : Config G n) (x : G) :
    ‖liftGenerator (F - pinDiv (fun r => U r + B r) T q) x (q x)‖ ≤
      ‖liftGenerator (F - pinDiv (fun r => A r + B r) T q) x (q x)‖ +
      (Fintype.card (RotPlane n) : ℝ)^2 *
        ∑ y, ‖pinBlock (T q) y x‖ *
          ‖liftAtSite (fun a => liftBasisDeriv a (fun r => U r - A r) q) y‖ :=
  residual_change_of_div F (pinDiv (fun r => U r + B r) T q)
    (pinDiv (fun r => A r + B r) T q) (fun a => liftBasisDeriv a (fun r => U r - A r) q)
    (T q) q x (div_score_gap U A B hU hA hB T q)

end SigmaModel.PinGoodPatch
