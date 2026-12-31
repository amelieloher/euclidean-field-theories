module

public import SigmaModel.Statements.Grad.Weights
import SigmaModel.Proofs.Compact.LocalCentres.RefOrientation

/-!
# `GradReferenceSigma` (P2:L3274–3275)
On a regular grid, invariance under the translations by coarse blocks makes `sigma`
constant; in the full sum the diagonal terms cancel by the symmetry of the weights.
-/

public section

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

namespace GradReferenceSigma

/-- The summand of `sigma` at a fine site. -/
private noncomputable def density {X : Type*} [Fintype X] (W C : Matrix X X ℝ) (x : X) : ℝ :=
  -rowMass W x * C x x + (∑ y, W x y * (C x x + C y y - 2 * C x y)) / 2

private theorem density_invariant {X : Type*} [Fintype X] (W C : Matrix X X ℝ) (e : X ≃ X)
    (hW : ∀ x y, W (e x) (e y) = W x y) (hC : ∀ x y, C (e x) (e y) = C x y) (x : X) :
    density W C (e x) = density W C x := by
  unfold density rowMass
  congr 1
  · rw [← Equiv.sum_comp e (fun y => W (e x) y), hC]
    simp only [hW]
  · rw [← Equiv.sum_comp e (fun y => W (e x) y * (C (e x) (e x) + C y y - 2 * C (e x) y))]
    simp only [hW, hC]

private theorem sum_density {X : Type*} [Fintype X] (W C : Matrix X X ℝ)
    (hW : W.transpose = W) (hC : C.transpose = C) (hrow : ∀ x, rowMass W x = 1) :
    ∑ x, density W C x = -∑ x, (W * C) x x := by
  have hWs (x y : X) : W y x = W x y := congrFun (congrFun hW x) y
  have hCs (x y : X) : C y x = C x y := congrFun (congrFun hC x) y
  have hr (x : X) : ∑ y, W x y = 1 := hrow x
  have hcol : ∑ x, ∑ y, W x y * C y y = ∑ x, C x x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    simp only [hWs y]
    rw [hr, one_mul]
  have htr : ∑ x, (W * C) x x = ∑ x, ∑ y, W x y * C x y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply]
    simp only [hCs x]
  have hd (x : X) : density W C x =
      -(C x x) / 2 + (∑ y, W x y * C y y) / 2 - ∑ y, W x y * C x y := by
    have h : ∑ y, W x y * (C x x + C y y - 2 * C x y) =
        C x x + ∑ y, W x y * C y y - 2 * ∑ y, W x y * C x y := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hr, one_mul, mul_left_comm (W x _) 2, ← Finset.mul_sum]
    rw [density, hrow, h]
    ring
  simp only [hd, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_neg_distrib, hcol, ← htr]
  ring

private theorem sum_block (g : Grid) (hg : g.Legal) (hr : g.remainder = 0) (f : g.X → ℝ)
    (hf : ∀ (a : g.Y) x, f (CompactLocalCentres.fineTranslate g a x) = f x) (Y : g.Y) :
    ∑ x ∈ g.block Y, f x = ∑ x ∈ g.block 0, f x := by
  symm
  refine Finset.sum_equiv (CompactLocalCentres.fineTranslate g Y) (fun x => ?_)
    fun x _ => (hf Y x).symm
  simp only [Grid.block, Finset.mem_filter_univ,
    CompactLocalCentres.fineTranslate_index g hg hr, add_eq_right]

private theorem card_side (g : Grid) (hg : g.Legal) (hr : g.remainder = 0) :
    (Fintype.card g.X : ℝ) = (g.L : ℝ) ^ 2 * Fintype.card g.Y := by
  have h : g.fine = g.L * g.coarse := by
    have h := hg.2.2.1
    unfold Grid.remainder at hr
    omega
  have hn : Fintype.card g.X = g.L ^ 2 * Fintype.card g.Y := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, h]
    ring
  exact_mod_cast hn

end GradReferenceSigma

open GradReferenceSigma in
theorem GradReferenceSigma.proof : GradReferenceSigma.Stmt := by
  intro g hg hr W C hW hC hrow hinv Y
  have hf (a : g.Y) (x : g.X) :
      density W C (CompactLocalCentres.fineTranslate g a x) = density W C x := by
    have h (u v : g.X) :
        W (CompactLocalCentres.fineTranslate g a u) (CompactLocalCentres.fineTranslate g a v) =
          W u v ∧
        C (CompactLocalCentres.fineTranslate g a u) (CompactLocalCentres.fineTranslate g a v) =
          C u v := by
      simpa only [CompactLocalCentres.fineTranslate, Equiv.coe_addRight, Nat.cast_mul]
        using hinv a u v
    exact density_invariant W C _ (fun u v => (h u v).1) (fun u v => (h u v).2) x
  have htot : ∑ x, density W C x =
      Fintype.card g.Y * ∑ x ∈ g.block 0, density W C x := by
    rw [← Finset.sum_fiberwise Finset.univ g.index (density W C)]
    change ∑ a : g.Y, ∑ x ∈ g.block a, density W C x = _
    simp only [sum_block g hg hr _ hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : (g.L : ℝ) ≠ 0 := by
    have := hg.2.1
    exact_mod_cast (show g.L ≠ 0 by omega)
  have hY : (Fintype.card g.Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (g.L : ℝ)⁻¹ ^ 2 * ∑ x ∈ g.block Y, density W C x = -traceMean W C
  rw [sum_block g hg hr _ hf, traceMean, ← neg_div, ← sum_density W C hW hC hrow, htot,
    card_side g hg hr]
  field_simp

end SigmaModel
