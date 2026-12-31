module

public import SigmaModel.Proofs.Grad.StripSigma.FoldDensity
public import SigmaModel.Proofs.Grad.StripSigma.BlockGeometry
import SigmaModel.Proofs.Grad.StripColumns.Blocks
import SigmaModel.Proofs.Compact.Margins.Grid
import Mathlib.Tactic.Linarith

/-!
# Block averaging in `GradStripSigma` (P2:L3281–3292)

Compare the two finite densities on matched lifted blocks. Blocks near the
enlarged intervals instead use the uniform absolute density bound.
-/

public section

namespace SigmaModel.GradStripSigma

open SigmaModel.Compact SigmaModel.Grad SigmaModel.Pred
open GradStripColumns

private theorem abs_hasSum_const {X : Type*} {f : X → ℝ} {c n M : ℝ}
    (hf : HasSum f c) (hn : HasSum (fun _ : X => (1:ℝ)) n)
    (hb : ∀ x, |f x| ≤ M) :
    |c| ≤ M*n := by
  have hm := hn.mul_left M
  simp only [mul_one] at hm
  have hs := hm.summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb
  calc
    _ = |∑' x, f x| := by rw [hf.tsum_eq]
    _ ≤ ∑' x, |f x| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := f) (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ _ := (hs.tsum_le_tsum hb hm.summable).trans_eq hm.tsum_eq

private noncomputable def blockTranslate {g gb : Grid} (hg : g.Legal) (hgb : gb.Legal)
    (hr : gb.remainder = 0) (hL : gb.L = g.L) (Y : Lattice)
    (hfar : g.L < cutDistance ((Periods.square g.coarse g.coarse).proj Y)) :
    {x : Lattice // g.liftIndex x = Y} ≃ {x : Lattice // gb.liftIndex x = Y} := by
  have hD : stepNorm (Y-Y) + g.L <
      cutDistance ((Periods.square g.coarse g.coarse).proj Y) := by
    simpa [stepNorm] using hfar
  have hb := aligned_block_iff hg hgb hr hL Y Y
  refine
    { toFun := fun x => ⟨x.val-shift g Y, (hb x.val hD).mp x.property⟩
      invFun := fun y => ⟨y.val+shift g Y, (hb _ hD).mpr
        ((add_sub_cancel_right y.val (shift g Y)).symm ▸ y.property)⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.val (shift g Y))
      right_inv := fun y => Subtype.ext (add_sub_cancel_right y.val (shift g Y)) }

/-- Pointwise comparison along matched plane lifts bounds the difference of the
two block sums, even when the quotient periods differ. -/
theorem matched_block_sum {g gb : Grid} (hg : g.Legal) (hgb : gb.Legal)
    (hr : gb.remainder = 0) (hL : gb.L = g.L) (Y : Lattice)
    (hfar : g.L < cutDistance ((Periods.square g.coarse g.coarse).proj Y))
    (f : g.X → ℝ) (h : gb.X → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, g.liftIndex x = Y →
      |f ((Periods.square g.fine g.fine).proj x) -
        h ((Periods.square gb.fine gb.fine).proj (x-shift g Y))| ≤ M) :
    |(∑ x ∈ g.block ((Periods.square g.coarse g.coarse).proj Y), f x) -
       ∑ y ∈ gb.block ((Periods.square gb.coarse gb.coarse).proj Y), h y| ≤
      M*((g.L+1:ℝ)^2) := by
  let e := blockTranslate hg hgb hr hL Y hfar
  have hs := fibre_hasSum hg Y f
  have ht0 := e.hasSum_iff.mpr (fibre_hasSum hgb Y h)
  have ht := hs.sub ht0
  have hn := fibre_hasSum hg Y (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hn
  have hcard := CompactMargins.block_card g hg ((Periods.square g.coarse g.coarse).proj Y)
  exact (abs_hasSum_const ht hn (fun x => hb x.val x.property)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hM)

/-- A whole block can be estimated uniformly by bounding the density at every site. -/
theorem sigma_abs_of_density_bound (g : Grid) (hg : g.Legal) (W C : Matrix g.X g.X ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |density W C x| ≤ M) (Y : g.Y) :
    |sigma g W C Y| ≤ (g.L : ℝ)⁻¹ ^ 2 * ((g.L+1 : ℝ)^2 * M) := by
  rw [sigma_sum_density, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
  calc
    _ ≤ ∑ _ ∈ g.block Y, M := Finset.sum_le_sum fun x _ => hb x
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast CompactMargins.block_card g hg Y

end SigmaModel.GradStripSigma
