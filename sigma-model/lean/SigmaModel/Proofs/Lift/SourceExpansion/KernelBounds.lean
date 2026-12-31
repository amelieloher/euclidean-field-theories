module

public import SigmaModel.Proofs.Lift.SourceExpansion.BlockQuadratic
import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Weighted rows of the joint quadratic form (L4028–L4042)
-/

public section

open scoped Matrix
namespace SigmaModel.LiftSource

open ObsEnergy

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Uniform joint row bound from the scalar kinetic form and block average. -/
theorem jointQuadratic_row_bound (dist : X ⊕ Y → X ⊕ Y → ℝ)
    (hn : ∀ x y, 0 ≤ dist x y) (hs : ∀ x y, dist x y = dist y x)
    (hself : ∀ x, dist x x = 0) (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (a B : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (K : Matrix X X ℝ) (Q : Matrix Y X ℝ)
    (hK : KernelLe (fun x y => dist (Sum.inl x) (Sum.inl y)) a K B B)
    (hQ : KernelLe (fun x Y => dist (Sum.inl x) (Sum.inr Y)) a Qᵀ B B) :
    ∀ s, ∑ t, Real.exp (a * dist s t) * ‖jointQuadratic K Q s t‖ ≤ B ^ 2 + 2 * B + 1 := by
  classical
  have hQt : KernelLe (fun Y x => dist (Sum.inr Y) (Sum.inl x)) a Q B B :=
    ⟨fun y => by simpa only [Matrix.transpose_apply, hs (Sum.inr y)] using hQ.2 y,
     fun x => by simpa only [Matrix.transpose_apply, hs (Sum.inr _)] using hQ.1 x⟩
  have hprod := Bg.KernelProduct.proof X Y X ℝ
    (fun x y => dist (Sum.inl x) (Sum.inr y)) (fun y x => dist (Sum.inr y) (Sum.inl x))
    (fun x y => dist (Sum.inl x) (Sum.inl y)) a Qᵀ Q B B B B ha hB hB hB hB
    (fun _ _ => hn _ _) (fun _ _ => hn _ _) (fun _ _ _ => htri _ _ _) hQ hQt
  have hprod' : KernelLe (fun x y => dist (Sum.inl x) (Sum.inl y)) a (Qᵀ * Q) (B * B) (B * B) := by
    have he : (fun x z => ∑' y, Qᵀ x y * Q y z) = (Qᵀ * Q : Matrix X X ℝ) := by
      funext x z
      rw [tsum_fintype, Matrix.mul_apply]
    rw [he] at hprod
    exact hprod.2
  have hsum := kernel_add hK hprod'
  intro s
  cases s with
  | inl x =>
    rw [Fintype.sum_sum_type]
    have h₁ := (hsum.1 x).2
    have h₂ := (hQ.1 x).2
    rw [tsum_fintype] at h₁ h₂
    change (∑ y, Real.exp (a * dist (Sum.inl x) (Sum.inl y)) * ‖(K + Qᵀ * Q) x y‖) +
      ∑ y, Real.exp (a * dist (Sum.inl x) (Sum.inr y)) * ‖(-Qᵀ) x y‖ ≤ _
    simp only [Matrix.neg_apply, norm_neg]
    have h₁' : ∑ y, Real.exp (a * dist (Sum.inl x) (Sum.inl y)) *
        ‖(K + Qᵀ * Q) x y‖ ≤ B + B * B := by simpa only [Matrix.add_apply] using h₁
    exact (add_le_add h₁' h₂).trans (by ring_nf; linarith)
  | inr y =>
    rw [Fintype.sum_sum_type]
    have h₁ := (hQt.1 y).2
    rw [tsum_fintype] at h₁
    change (∑ x, Real.exp (a * dist (Sum.inr y) (Sum.inl x)) * ‖(-Q) y x‖) +
      (∑ z, Real.exp (a * dist (Sum.inr y) (Sum.inr z)) * ‖(1 : Matrix Y Y ℝ) y z‖) ≤ _
    simp only [Matrix.neg_apply, norm_neg]
    have h₂ : (∑ z, Real.exp (a * dist (Sum.inr y) (Sum.inr z)) *
        ‖(1 : Matrix Y Y ℝ) y z‖) = 1 := by
      rw [Finset.sum_eq_single y]
      · simp [hself]
      · intro z _ hz
        simp [hz.symm]
      · simp
    rw [h₂]
    nlinarith

/-- Tensoring with the identity on the spin components leaves each row sum unchanged. -/
theorem jointTensor_row_mass {n : ℕ} (dist : X ⊕ Y → X ⊕ Y → ℝ) (a : ℝ)
    (H : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (i : JointLabel X Y n) :
    (∑ j, Real.exp (a * dist (labelSite i) (labelSite j)) * ‖jointTensor H i j‖) =
      ∑ s, Real.exp (a * dist (labelSite i) s) * ‖H (labelSite i) s‖ := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  let k := labelComponent i
  let s := labelSite i
  change (∑ x : X, ∑ j : Fin n, Real.exp (a * dist s (Sum.inl x)) *
    ‖if k = j then H s (Sum.inl x) else 0‖) +
    (∑ y : Y, ∑ j : Fin n, Real.exp (a * dist s (Sum.inr y)) *
      ‖if k = j then H s (Sum.inr y) else 0‖) = _
  simp [apply_ite, s]

end SigmaModel.LiftSource
