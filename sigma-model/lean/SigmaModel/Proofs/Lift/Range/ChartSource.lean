module

public import SigmaModel.Proofs.Lift.Range.ChartScore
public import SigmaModel.Proofs.Lift.UncutEquivariance.Source

/-! Locality of the centered joint source in LiftUncutRange, L4003–L4006. -/

public section

open scoped Matrix
namespace SigmaModel.LiftRange

open Bg

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {n : ℕ}
variable {D : LiftChart X Y n} {ν : Y → ℝ} {R : ℝ} (h : JointLocal D ν R)

omit [Fintype X] [DecidableEq X] in
private theorem single_pred_zero (P : X → Y → ℝ) (a : LiftLabel Y n)
    (x : LiftLabel X n) (hp : P x.1 a.1 = 0) :
    (liftPlaneKernel P *ᵥ Pi.single a 1) x = 0 := by
  rw [LiftUncut.plane_mulVec]
  apply Finset.sum_eq_zero
  intro Y _
  by_cases he : Y = a.1
  · rw [he, hp, zero_mul]
  · have he' : (Y, x.2) ≠ a := fun he' => he (congrArg Prod.fst he')
    simp [Pi.single_eq_of_ne he']

omit [Fintype X] in
include h in
private theorem input_term_eq (P : X → Y → ℝ) (a : LiftLabel Y n)
    (hp : ∀ x, R < ν (D.parent x) → P x a.1 = 0)
    {q q' : Config X n} {V V' : Config Y n}
    (hq : ∀ x, ν (D.parent x) ≤ 2 * R → q x = q' x)
    (hV : ∀ Y, ν Y ≤ 2 * R → V Y = V' Y) (x : LiftLabel X n) :
    (liftPlaneKernel P *ᵥ Pi.single a 1) x * liftBasisDeriv x (fun v => jointAction D v V) q =
      (liftPlaneKernel P *ᵥ Pi.single a 1) x *
        liftBasisDeriv x (fun v => jointAction D v V') q' := by
  by_cases hx : ν (D.parent x.1) ≤ R
  · congr 1
    apply h.input_deriv
    · intro y hy
      apply hq
      change |ν (D.parent x.1) - ν (D.parent y)| ≤ R at hy
      linarith [(abs_le.mp hy).1]
    · intro Y hy
      apply hV
      change |ν (D.parent x.1) - ν Y| ≤ R at hy
      linarith [(abs_le.mp hy).1]
  · rw [single_pred_zero P a x (hp x.1 (lt_of_not_ge hx)), zero_mul, zero_mul]

omit [Fintype X] [Fintype Y] in
include h in
private theorem output_term_eq (a : LiftLabel Y n) (ha : ν a.1 = 0)
    {q q' : Config X n} {V V' : Config Y n}
    (hq : ∀ x, ν (D.parent x) ≤ 2 * R → q x = q' x)
    (hV : ∀ Y, ν Y ≤ 2 * R → V Y = V' Y) (b : LiftLabel Y n) :
    (Pi.single a 1 : LiftLabel Y n → ℝ) b * liftBasisDeriv b (jointAction D q) V =
      (Pi.single a 1 : LiftLabel Y n → ℝ) b * liftBasisDeriv b (jointAction D q') V' := by
  by_cases hb : b = a
  · subst b
    congr 1
    apply h.output_deriv
    · intro y hy
      apply hq
      change |ν a.1 - ν (D.parent y)| ≤ R at hy
      linarith [(abs_le.mp hy).1, h.nonneg]
    · intro Y hy
      apply hV
      change |ν a.1 - ν Y| ≤ R at hy
      linarith [(abs_le.mp hy).1, h.nonneg]
  · simp [Pi.single_eq_of_ne hb]

include h in
/-- A joint source at a single output label reads only the supported input score stencils
and its own output stencil. -/
theorem joint_source_eq (P : X → Y → ℝ) (a : LiftLabel Y n)
    (ha : ν a.1 = 0) (hp : ∀ x, R < ν (D.parent x) → P x a.1 = 0)
    {V V' : Config Y n} {z z' : X × Fin n → ℝ}
    (hV : ∀ Y, ν Y ≤ 2 * R → V Y = V' Y)
    (hz : Set.EqOn z z' {j | coordRadius D ν j ≤ 2 * R}) :
    liftJointDiv (jointAction D) (fun _ _ => liftPlaneKernel P) (Pi.single a 1)
        (D.read V z) V =
      liftJointDiv (jointAction D) (fun _ _ => liftPlaneKernel P) (Pi.single a 1)
        (D.read V' z') V' := by
  have hq (x : X) (hx : ν (D.parent x) ≤ 2 * R) : D.read V z x = D.read V' z' x :=
    read_eq D x (hV _ hx) (fun j => hz (show coordRadius D ν (x, j) ≤ 2 * R from hx))
  simp only [LiftUncut.jointDiv_const]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun x _ => input_term_eq h P a hp hq hV x)
    (Finset.sum_congr rfl fun b _ => output_term_eq h a ha hq hV b)

end SigmaModel.LiftRange
