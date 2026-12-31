module

public import SigmaModel.Proofs.Step.FormalContraction.Spatial
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds

/-!
# Difference bounds for the prediction substitution
L6845–L6850. The displacement of a parent label is controlled in terms of
the original displacement and the distance from the row to the block base.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical
open scoped Matrix

private theorem plane_base (g : StepGrid) (Y : Lattice) :
    Periods.plane.blockBase g Periods.plane Y = g.mat *ᵥ Y := by
  simp [Periods.blockBase, Periods.siteOf, Periods.plane]

private theorem weight_product (σ : ℝ) (hσ : 0 ≤ σ) (y r d : Lattice)
    (h : euclNorm y ≤ 2 + euclNorm r + euclNorm d) :
    latticeWeight σ y ≤ 27 * Real.exp (2*σ) * latticeWeight σ r * latticeWeight σ d := by
  have hr : 0 ≤ euclNorm r := Real.sqrt_nonneg _
  have hd : 0 ≤ euclNorm d := Real.sqrt_nonneg _
  have hy : 0 ≤ euclNorm y := Real.sqrt_nonneg _
  have hp : 1+euclNorm y ≤ 3*(1+euclNorm r)*(1+euclNorm d) := by
    nlinarith [mul_nonneg hr hd]
  have he : Real.exp (σ*euclNorm y) ≤
      Real.exp (2*σ)*Real.exp (σ*euclNorm r)*Real.exp (σ*euclNorm d) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h hσ])
  rw [latticeWeight_formula,latticeWeight_formula,latticeWeight_formula]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hp 3) he
    (Real.exp_nonneg _) (by positivity)).trans_eq ?_
  ring

private theorem row_geometry (g : StepGrid) (hg : g.IsLawful) (o r Y : Lattice)
    (ho : g.index o = 0) :
    euclNorm Y ≤ 2+euclNorm r+euclNorm (o+r-g.mat *ᵥ Y) := by
  have hℓ : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hd : 0 ≤ euclNorm (o+r-g.mat *ᵥ Y) := Real.sqrt_nonneg _
  have hr : 0 ≤ euclNorm r := Real.sqrt_nonneg _
  have h := ObsEnergy.euclNorm_add_le (o+r) (-(o+r-g.mat *ᵥ Y))
  rw [show o+r+ -(o+r-g.mat *ᵥ Y) = g.mat *ᵥ Y by abel,
    ObsTorus.norm_mat hg, ObsEnergy.euclNorm_neg] at h
  have h2 := ObsEnergy.euclNorm_add_le o r
  have h3 := ObsEnergy.block_diameter hg ho
  have h4 : (g.side : ℝ)*euclNorm Y ≤ 2*g.side + euclNorm r + euclNorm (o+r-g.mat *ᵥ Y) :=
    by linarith
  have hpos : (0 : ℝ) < g.side := by linarith
  refine le_of_mul_le_mul_left ?_ hpos
  refine h4.trans ?_
  have hr' := mul_nonneg hr (sub_nonneg.mpr hℓ)
  have hd' := mul_nonneg hd (sub_nonneg.mpr hℓ)
  nlinarith

noncomputable def rowDifferenceConstant (σ₀ c : ℝ) : ℝ :=
  54 * Real.exp (2*σ₀) * (1 + 6/c)^3

theorem rowDifferenceConstant_pos {σ₀ c : ℝ} (hc : 0 < c) :
    0 < rowDifferenceConstant σ₀ c := by unfold rowDifferenceConstant; positivity

theorem predArray_difference (g : StepGrid) (hg : g.IsLawful)
    (P P' : Lattice → Lattice → ℝ) {c t σ σ₀ : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hσσ₀ : σ ≤ σ₀) (hσc : σ ≤ c/2)
    (h : KernelLe (fun x Y => Periods.plane.dist x
      (Periods.plane.blockBase g Periods.plane Y)) c (fun x Y => P x Y-P' x Y) t t)
    (o r : Lattice) (ho : g.index o = 0) :
    RowSummable (latticeWeight σ) (predArray g P o r-predArray g P' o r) ∧
      rowNorm (latticeWeight σ) (predArray g P o r-predArray g P' o r) ≤
        rowDifferenceConstant σ₀ c*t*latticeWeight σ r := by
  let C := 27*Real.exp (2*σ₀)*(1+6/c)^3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh (r : Lattice) (Y : Lattice) :
      latticeWeight σ Y ≤ C*latticeWeight σ r *
        Real.exp (c*Periods.plane.dist (o+r) (Periods.plane.blockBase g Periods.plane Y)) := by
    let d := o+r-g.mat *ᵥ Y
    have hp := weight_product σ hσ Y r d (row_geometry g hg o r Y ho)
    have hd : latticeWeight σ d ≤ (1+6/c)^3*Real.exp (c*euclNorm d) :=
      polyWeight_exp_le hc hσc (toPlane d)
    have hdist : Periods.plane.dist (o+r) (Periods.plane.blockBase g Periods.plane Y) =
        euclNorm d := by
      rw [plane_dist_eq, plane_base, ← ObsTorus.euclNorm_neg, neg_sub]
    rw [hdist]
    refine hp.trans ?_
    have hE : Real.exp (2*σ) ≤ Real.exp (2*σ₀) := Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by norm_num)) (latticeWeight_pos _ _).le)
      hd (latticeWeight_pos _ _).le
      (mul_nonneg (by positivity) (latticeWeight_pos _ _).le)).trans_eq ?_
    dsimp [C]
    ring
  let D := fun x Y => P x Y-P' x Y
  have hrow (r : Lattice) : RowSummable (latticeWeight σ) (D (o+r)) ∧
      rowNorm (latticeWeight σ) (D (o+r)) ≤ C*latticeWeight σ r*t := by
    have hR := h.1 (o+r)
    have hm (Y : Lattice) : |D (o+r) Y| * latticeWeight σ Y ≤
        (C*latticeWeight σ r) *
          (Real.exp (c*Periods.plane.dist (o+r)
            (Periods.plane.blockBase g Periods.plane Y))*‖D (o+r) Y‖) := by
      rw [Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hh r Y) (abs_nonneg _)).trans_eq ?_
      ring
    have sh := Summable.of_nonneg_of_le
      (fun Y => mul_nonneg (abs_nonneg _) (latticeWeight_pos σ Y).le)
      hm (hR.1.mul_left (C*latticeWeight σ r))
    refine ⟨sh,(sh.tsum_le_tsum hm (hR.1.mul_left _)).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hR.2 (mul_nonneg hC (latticeWeight_pos _ _).le)
  have h0 : RowSummable (latticeWeight σ) (D o) ∧
      rowNorm (latticeWeight σ) (D o) ≤ C*t := by
    have h := hrow 0
    simpa [latticeWeight_formula,euclNorm] using h
  have he : predArray g P o r - predArray g P' o r = D (o+r)-D o := by
    funext Y
    simp [predArray,ho,D]
    ring
  rw [he,sub_eq_add_neg,← neg_one_smul ℝ]
  have hw : ∀ y, 0 ≤ latticeWeight σ y := fun y => (latticeWeight_pos _ _).le
  refine ⟨rowSummable_add hw (hrow r).1 (rowSummable_smul h0.1 (-1)),?_⟩
  refine (rowNorm_add hw (hrow r).1 (rowSummable_smul h0.1 (-1))).trans ?_
  rw [rowNorm_smul, _root_.abs_neg, abs_one, one_mul]
  have hw1 : 1 ≤ latticeWeight σ r := by
    simpa using latticeWeight_pow_le hσ r 0 (by decide)
  have h0' := h0.2.trans (le_mul_of_one_le_right (mul_nonneg hC ht) hw1)
  exact (add_le_add (hrow r).2 h0').trans_eq (by
    dsimp [C,rowDifferenceConstant]; ring)

end SigmaModel.FormalContraction
