module

public import SigmaModel.Statements.Bg.Sphere.ShortestRotation
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.GroupTheory.OrderOfElement

/-!
# b.quaternion

x.s1415.labels uses unit quaternions acting on the first three coordinates
and the order-four lift over the half turn (L6147–6153).
u.s1415.homotopy uses smooth exponential arcs with fixed relative logarithms
and multiplication (L6149–6155). The ambient dimension condition is L198.
-/

@[expose] public section

namespace SigmaModel.Bg

noncomputable section

/-- Quaternion (k), over the half turn fixing the third coordinate. -/
def halfTurnLift : Quaternion ℝ := ⟨0, 0, 0, 1⟩

/-- Pure quaternion associated with the initial three coordinates. -/
def spinImaginary {n : ℕ} (hn : 3 ≤ n) (v : Amb n) : Quaternion ℝ :=
  ⟨0, v ⟨0, by omega⟩, v ⟨1, by omega⟩, v ⟨2, by omega⟩⟩

/-- Conjugation on the first three coordinates, with the rest fixed. -/
def quaternionSpin {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ) (v : Amb n) : Amb n :=
  let u := a * spinImaginary hn v * star a
  WithLp.toLp 2 fun j =>
    if j.val = 0 then u.imI else if j.val = 1 then u.imJ else
      if j.val = 2 then u.imK else v j

/-- Unit quaternion action, determinant one and the required half turn.
The norm-one premise holds for all label powers and all arc values. -/
def Quaternion.Stmt : Prop :=
  ‖halfTurnLift‖ = 1 ∧ orderOf halfTurnLift = 4 ∧
    ∀ (n : ℕ) (hn : 3 ≤ n),
      (∀ a : Quaternion ℝ, ‖a‖ = 1 →
        ∃ g : Amb n ≃ₗᵢ[ℝ] Amb n, (∀ v, g v = quaternionSpin hn a v) ∧
          (spinMatrix g.toContinuousLinearEquiv.toContinuousLinearMap).det = 1) ∧
      (∀ a b : Quaternion ℝ, ‖a‖ = 1 → ‖b‖ = 1 → ∀ v,
        quaternionSpin hn (a * b) v = quaternionSpin hn a (quaternionSpin hn b v)) ∧
      ∀ (v : Amb n) (i : Fin n),
        quaternionSpin hn halfTurnLift v i = if i.val < 2 then -v i else v i

/-- Logarithm for the relative element in L6149. Mathlib's
`Quaternion.exp_of_re_eq_zero` gives the arc formula and `Quaternion.norm_exp`
gives norm one at every time. At identity take the zero logarithm. -/
def QuaternionArc.Stmt : Prop :=
  ∀ a : Quaternion ℝ, ‖a‖ = 1 →
    ∃ u : Quaternion ℝ, u.re = 0 ∧ (a = 1 → u = 0) ∧
      NormedSpace.exp u = a ∧ ∀ t : ℝ, ‖NormedSpace.exp (t • u)‖ = 1

end

end SigmaModel.Bg
