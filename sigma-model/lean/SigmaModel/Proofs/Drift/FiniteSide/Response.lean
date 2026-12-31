module

public import SigmaModel.Proofs.Drift.FiniteSide.Average
public import SigmaModel.Proofs.Drift.FiniteSide.Translation

/-!
# Finite-side response for `DriftFiniteSide`

L332–L337 and L2664 express the response using the Hessian of the negative
logarithm of the level density in the spin angle coordinates.
-/

public section

namespace SigmaModel.DriftFiniteSide

variable {n : ℕ}

/-- The level potential in independent angle coordinates at a fixed alignment. -/
@[expose] noncomputable def levelAngles {L w : ℕ} [NeZero L] [NeZero w]
    (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ)
    {e v : Amb n} (h : IsFrame e v) (a : Site w w → ℝ) : ℝ :=
  levelPotential φ L w β j b (fun x => tilt h (a x))

open Classical in
/-- The stiffness sum reads the off-diagonal entries of the angle Hessian. -/
theorem stiffnessSum_eq_angleHessian {L w : ℕ} [NeZero L] [NeZero w]
    (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ)
    {e v : Amb n} (h : IsFrame e v)
    (hs : ContDiffAt ℝ 2 (levelAngles (L := L) (w := w) φ β j b h) 0) :
    stiffnessSum h φ L w β j b =
      -(1 / 4) * ∑ x : Site w w, sqNorm x *
        angleHessian (levelAngles (L := L) (w := w) φ β j b h)
          (Pi.single 0 1) (Pi.single x 1) := by
  unfold stiffnessSum
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · subst x
    simp [sqNorm, ZMod.valMinAbs_zero]
  congr 1
  rw [← mixed_deriv_eq_angleHessian hs]
  congr 1
  funext s
  congr 1
  funext t
  unfold levelAngles
  congr 1
  funext y
  by_cases hy : y = 0
  · subst y
    simp [twoTilt, Ne.symm hx]
  by_cases hyx : y = x
  · subst y
    simp [twoTilt, hx]
  · simp [twoTilt, hy, hyx]

theorem levelAngles_hessian_translate {L w : ℕ} [NeZero L] [NeZero w] (hn : 0 < n)
    (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ) {e v : Amb n} (h : IsFrame e v)
    (hs : ContDiffAt ℝ 2 (levelAngles (L := L) (w := w) φ β j b h) 0)
    (x y : Site w w) :
    let f := levelAngles (L := L) (w := w) φ β j b h
    angleHessian f (Pi.single x 1) (Pi.single y 1) =
      angleHessian f (Pi.single 0 1) (Pi.single (y - x) 1) := by
  intro f
  rw [← mixed_deriv_eq_angleHessian hs, ← mixed_deriv_eq_angleHessian hs]
  congr 1
  funext s
  congr 1
  funext t
  unfold levelAngles
  rw [← levelPotential_translate hn φ β j b x]
  congr 1
  funext z
  simp only [Function.comp_apply, Equiv.coe_addLeft, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  have h0 : x + z = x ↔ z = 0 := by simp
  have h1 : x + z = y ↔ z = y - x := by
    constructor
    · intro hz
      rw [← hz]
      abel
    · intro hz
      rw [hz]
      abel
  simp only [h0, h1]

theorem stiffnessSum_eq_averageResponse {L w : ℕ} [NeZero L] [NeZero w] (hn : 0 < n)
    (φ : ℝ → ℝ) (β : ℝ) (j : ℕ) (b : ℕ → ℝ) {e v : Amb n} (h : IsFrame e v)
    (hs : ContDiffAt ℝ 2 (levelAngles (L := L) (w := w) φ β j b h) 0) :
    stiffnessSum h φ L w β j b =
      averageResponse sqNorm (fun x y =>
        angleHessian (levelAngles (L := L) (w := w) φ β j b h)
          (Pi.single x 1) (Pi.single y 1)) := by
  rw [averageResponse_eq_row _ _ (levelAngles_hessian_translate hn φ β j b h hs)]
  exact stiffnessSum_eq_angleHessian φ β j b h hs

end SigmaModel.DriftFiniteSide
