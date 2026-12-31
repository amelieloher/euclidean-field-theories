module

public import SigmaModel.Proofs.Spin.Contraction.WindowInterior
public import SigmaModel.Proofs.Spin.Contraction.MeanBond
public import SigmaModel.Proofs.Spin.Contraction.LiftedOutput

/-!
# Verification of the mean-bond hypothesis for the chart tail

L3332 and L3445. For an internal fine bond, the centered output
increments give a mean difference of order log squared divided by L.
-/

public section

namespace SigmaModel.SpinContraction

open Bg ObsTorus
open scoped Matrix

/-- The nearest-neighbour mean difference in the realized chart. -/
theorem mean_internal_bonds {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (φ : ℝ → ℝ) (hr : L ≤ r) (hg : (ordinaryGrid φ L).IsLawful)
    (o : Lattice) {b' : ℝ} (hb' : 1 < b') (hnoise : 0 < spinNoise D.b)
    (hRatio : spinNoise b' / spinNoise D.b ≤ 2)
    (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (hY : Y.1 = (ordinaryGrid φ L).index o)
    (hS : ∀ y : (spinAux L r).Grp 1, (ordinaryGrid φ L).index o +
      ((spinAux L r).per 1).lift y ∈ spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n)
    (hV : spinGood b' 3 V) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ x : (spinAux L r).Grp 0, ∑ y, D.ops.pred x y = 1)
    (hrow : ∀ (x x' : (spinAux L r).Grp 0) (w : (spinAux L r).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ ((spinAux L r).per 1).dist
        (((spinAux L r).per 0).blockOf (ordinaryGrid φ L) ((spinAux L r).per 1) x) y ^ 2) →
      ((spinAux L r).per 0).dist x x' ≤ L →
      ‖(∑ y, D.ops.pred x' y • w y) - ∑ y, D.ops.pred x y • w y‖ ≤
        B / L * ((spinAux L r).per 0).dist x x') :
    let _X := spinAux L r
    let g := ordinaryGrid φ L
    let v := V ∘ liftedOutputLabel (g.index o) hS
    let m := D.mean v
    ∀ d ∈ spinBonds (spinWindow o r),
      ‖(WithLp.toLp 2 fun j : Fin n => m (inputLabel g o d.2.1,j) -
        m (inputLabel g o d.1.1,j) : Amb n)‖ ≤ 36 * Real.log b' ^ 2 * (B / L) := by
  intro X g v m d hd
  let x := inputLabel (L := L) (r := r) g o d.1.1
  let x' := inputLabel (L := L) (r := r) g o d.2.1
  let block := (X.per 0).blockOf g (X.per 1)
  let w := D.coords v
  have he : v 0 = V Y := congrArg V (liftedOutputLabel_zero (g.index o) Y hY hS)
  have hdist : (X.per 0).dist x x' ≤ 1 := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hd).2
    unfold x x' inputLabel
    have H := ObsTorus.dist_sub_le (X.per 0) (d.1.1 - g.mat *ᵥ g.index o)
      (d.2.1 - g.mat *ᵥ g.index o)
    rw [sub_sub_sub_cancel_right, hi, show d.1.1 - (d.1.1 + unitStep i) = -unitStep i by abel,
      euclNorm_neg] at H
    rw [hi]
    change (X.per 0).dist ((X.per 0).proj (d.1.1 - g.mat *ᵥ g.index o))
      ((X.per 0).proj (d.1.1 + unitStep i - g.mat *ᵥ g.index o)) ≤ 1
    fin_cases i <;> simpa [euclNorm, unitStep] using H
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.pos L)
  let C := 36 * Real.log b' ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity [Real.log_pos hb']
  have hw (y : X.Grp 1) : ‖w y - w (block x)‖ ≤ C * (X.per 1).dist (block x) y ^ 2 := by
    have hInterior := input_block_interior hr φ hg o d.1
    have hside : towerSide L (spinAuxSide L r) 1 1 = spinAuxSide L r := by simp [towerSide]
    have hInterior' : ∀ μ : Fin 2,
        |(((X.per 1).lift (block x)) μ : ℝ)| ≤ (towerSide L (spinAuxSide L r) 1 1 : ℝ) / 4 := by
      rw [hside]
      exact hInterior
    have h := output_local_quadratic_weight (g.index o) V hnoise hV (V Y)
      (liftedOutputLabel (g.index o) hS) (fun _ => rfl) (block x) hInterior' y
    change ‖(spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (v y : Amb n) -
      (spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (v (block x) : Amb n)‖ ≤ _ at h
    unfold w SpinAuxiliary.coords SpinAuxiliary.pole
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_right (by
      dsimp only [C]
      have H' := mul_le_mul_of_nonneg_right hRatio (show 0 ≤ 18 * Real.log b' ^ 2 by positivity)
      convert H' using 1 <;> ring) (sq_nonneg _))
  have H := mean_bond_of_row_bounds (X.per 1) block D.ops.pred w x x' hC hm
    (fun v hv => (hrow x x' v hv (hdist.trans hL₁)).trans
      ((mul_le_mul_of_nonneg_left hdist (div_nonneg hB hLp.le)).trans_eq (mul_one _))) hw
  have heq : (WithLp.toLp 2 fun j : Fin n => m (x',j) - m (x,j) : Amb n) =
      (∑ y, D.ops.pred x' y • w y) - ∑ y, D.ops.pred x y • w y := by
    ext j
    simp [m, SpinAuxiliary.mean, w, PiLp.sub_apply, smul_eq_mul]
  rw [heq]
  exact H

end SigmaModel.SpinContraction
