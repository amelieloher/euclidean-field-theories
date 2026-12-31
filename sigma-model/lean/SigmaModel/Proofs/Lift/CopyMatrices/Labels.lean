module

public import SigmaModel.Proofs.Lift.CopyMatrices.Bounds
public import SigmaModel.Proofs.Lift.CopyMatrices.Tensor

/-!
# Copying matrices

LiftCopyMatrices, L4158–L4164. The deterministic site majorants from the backwards
induction dominate the labelled matrix entries, and the ordinary-grid residue
count gives the column bounds.
-/

public section

namespace SigmaModel

open scoped Matrix

noncomputable section

namespace LiftCopyProof

variable {X : TorusChain} {n L k : ℕ}

/-- An arbitrary site majorant also dominates labels with finite plane tags. -/
theorem tagged_mass {j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {φ : ℝ → ℝ} (hL : 0 < L)
    (hX : X.IsCompatible (fun _ : ℕ => ordinaryGrid φ L) k) (hj : j ≤ k)
    (K : RowBound (siteShift X L k j) (siteShift X L k k) r) :
    Mass (fun (x : LiftLabel (X.Grp j) n) (y : LiftLabel (X.Grp k) n) => K.val x.1 y.1)
      ((Fintype.card (Bg.RotPlane n) + 1 : ℝ)*r)
      (((Fintype.card (Bg.RotPlane n) + 1 : ℝ)*r)*(L : ℝ)^(2*(k-j))) := by
  refine ⟨fun x y => K.nonneg x.1 y.1, ?_, ?_⟩
  · intro x
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (K.row x.1)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Bg.RotPlane n)))
    exact h.trans (by nlinarith)
  · intro y
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (site_columns hL hX hj K y.1)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Bg.RotPlane n)))
    have hp : 0 ≤ (L : ℝ)^(2*(k-j)) := by positivity
    exact h.trans (by nlinarith [mul_nonneg hr hp])

theorem basis_norm {G : Type} [DecidableEq (LiftLabel G n)]
    (y : LiftLabel G n) (x : G) :
    ‖liftAtSite (Pi.single y (1 : ℝ)) x‖ ≤ unitMass x y.1 := by
  classical
  rcases y with ⟨y, τ⟩
  rw [EuclideanSpace.norm_eq]
  by_cases h : x = y
  · subst x
    have he (α : Bg.RotPlane n) :
        ‖(liftAtSite (Pi.single (y,τ) (1 : ℝ)) y).ofLp α‖^2 =
          if α = τ then 1 else 0 := by
      by_cases ha : α = τ <;> simp [liftAtSite, Pi.single_apply, ha]
    simp only [he]
    simp [unitMass]
  · have he (α : Bg.RotPlane n) :
        (liftAtSite (Pi.single (y,τ) (1 : ℝ)) x).ofLp α = 0 := by
      simp [liftAtSite, h]
    simp [he, unitMass, h]

theorem coord_le {G : Type} (v : LiftLabel G n → ℝ) (x : LiftLabel G n) :
    |v x| ≤ ‖liftAtSite v x.1‖ := by
  exact PiLp.norm_apply_le (liftAtSite v x.1) x.2

theorem coord_diff_le {G G' : Type} (v : LiftLabel G n → ℝ)
    (w : LiftLabel G' n → ℝ) (x : LiftLabel G n) (p : G') :
    |v x - w (p, x.2)| ≤ ‖liftAtSite v x.1 - liftAtSite w p‖ := by
  exact PiLp.norm_apply_le (liftAtSite v x.1 - liftAtSite w p) x.2

theorem matrix_basis {A B : Type} [Fintype B] [DecidableEq B] (M : Matrix A B ℝ) (x : A) (y : B) :
    (M *ᵥ Pi.single y (1 : ℝ)) x = M x y := by
  classical
  simp [Matrix.mulVec_single, Matrix.col]

end LiftCopyProof
end
end SigmaModel
