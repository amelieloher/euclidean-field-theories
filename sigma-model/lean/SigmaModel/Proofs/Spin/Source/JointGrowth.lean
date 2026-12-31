module

public import SigmaModel.Proofs.Spin.Source.PointGrowth
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights

/-!
# Mean and direction on the joint action coordinates
L3477–L3489. Coarse coordinates are located at their lifted block
centres in the fine auxiliary distance. Their polynomial growth is
controlled by the same anchored fine distance as the Gaussian inputs.
-/

public section

namespace SigmaModel.SpinSource

open Bg ObsTorus SpinContraction DriftHighPrediction
open scoped Matrix

/-- The coarse centered distance is bounded by a quadratic-weight-compatible
multiple of the fine distance from the input anchor. -/
theorem coarse_at_fine_dist {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) {T : Periods X} {Q : Periods Y}
    (hPQ : T.IsCoarse g Q) (x : X) (hx : T.blockOf g Q x = 0) (y : Y) :
    Q.dist 0 y ≤ 4 * (1 + T.dist x (T.proj (g.mat *ᵥ Q.lift y))) := by
  have hcenter : T.blockOf g Q (T.proj (g.mat *ᵥ Q.lift y)) = y := by
    rw [blockOf_project hg hPQ]
    have hi := hg.index_add 0 (Q.lift y)
    rw [zero_add, hg.origin, zero_add] at hi
    rw [hi, Q.proj_lift]
  have H := blockOf_dist hg hPQ x (T.proj (g.mat *ᵥ Q.lift y))
  rw [hx, hcenter] at H
  have hS : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  exact H.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_self (dist_nonneg _ _ _) hS)) (by norm_num))

/-- The growth bound on the actual full joint array and its fixed-pole
translation, as used by the connected-pairing estimate. -/
theorem point_joint_growth {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (hx : P.x.1 = P.o)
    (hY : P.Y.1 = P.grid.index P.o)
    (hreg : P.grid.IsLawful)
    (hPQ : ((spinAux L r).per 0).IsCoarse P.grid ((spinAux L r).per 1))
    (hb : 0 < spinNoise P.b') (hJ : 0 < P.J) (hg : 0 < spinNoise P.D.b)
    (hRatio : spinNoise P.b' / spinNoise P.D.b ≤ 2) (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ (w : (spinAux L r).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ euclNorm (((spinAux L r).per 1).lift y) ^ 2) →
      let v := fun x : Lattice => ∑ y, P.D.ops.pred (inputLabel P.grid P.o x) y • w y
      ‖v P.o‖ ≤ B ∧ ∀ x, ‖v x - v P.o‖ ≤ B / L * euclNorm (x - P.o) ^ 2)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u) :
    let X := spinAux L r
    let T := X.per 0
    let Q := X.per 1
    let I := (X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n)
    let loc : I → X.Grp 0 := Sum.elim Prod.fst (fun y => T.proj (P.grid.mat *ᵥ Q.lift y.1))
    let o := P.inLabel P.x
    let m : I → ℝ := Sum.elim P.mean P.coords
    let h : I → ℝ := Sum.elim (P.translated u) (P.dir u)
    let C := 1 + 2 * P.J * B + 2 * B / L * P.J + 2 * B + 2 * B / L + 32 * P.J + 32
    ∀ i, |m i| ≤ C * P.outputSize * (1 + T.dist o (loc i)) ^ 2 ∧
      |h i| ≤ C * P.outputSize * (1 + T.dist o (loc i)) ^ 2 := by
  intro X T Q I loc o m h C i
  have ha : 1 ≤ P.outputSize := (spinSize_chord_weight P.Y hb hJ P.V).1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h₁ : 0 ≤ 2 * P.J * B + 2 * B / L * P.J := by positivity
  have h₂ : 0 ≤ 2 * B + 2 * B / L := by positivity
  have h₃ : 0 ≤ 32 * P.J := by positivity
  have hanchor : T.blockOf P.grid Q o = 0 := by
    unfold o PredictionPoint.inLabel inputLabel
    rw [hx, blockOf_project hreg hPQ]
    have hd := hreg.index_add (P.o - P.grid.mat *ᵥ P.grid.index P.o) (P.grid.index P.o)
    rw [sub_add_cancel] at hd
    have he : P.grid.index (P.o - P.grid.mat *ᵥ P.grid.index P.o) = 0 :=
      add_right_cancel (by simpa only [zero_add] using hd.symm)
    rw [he, map_zero]
  rcases i with ⟨x,j⟩ | ⟨y,j⟩
  · have H := point_mean_growth P hx hY hb hJ hg hRatio B hB hrow u hu x
    change _ ≤ C * P.outputSize * (1 + T.dist o x) ^ 2 ∧
      _ ≤ C * P.outputSize * (1 + T.dist o x) ^ 2
    constructor
    · refine ((PiLp.norm_apply_le (P.meanAt x) j).trans H.1).trans ?_
      have hle : 2 * P.J * B + 2 * B / L * P.J ≤ C := by dsimp only [C]; linarith only [h₁, h₂, h₃]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (by linarith)) (sq_nonneg _)
    · refine ((PiLp.norm_apply_le (P.translatedAt u x) j).trans H.2).trans ?_
      have hle : 2 * B + 2 * B / L ≤ C := by dsimp only [C]; linarith only [h₁, h₂, h₃]
      exact mul_le_mul_of_nonneg_right
        (hle.trans (le_mul_of_one_le_right hC.le ha)) (sq_nonneg _)
  · let d := T.dist o (T.proj (P.grid.mat *ᵥ Q.lift y))
    have hd := coarse_at_fine_dist hreg hPQ o hanchor y
    have hdist : euclNorm (Q.lift y) = Q.dist 0 y := by
      rw [square_dist_eq_lift]
      change euclNorm (Q.lift y) = euclNorm (Q.lift (y - 0))
      rw [sub_zero]
    rw [← hdist] at hd
    have hsq : euclNorm (Q.lift y) ^ 2 ≤ (4 * (1 + d)) ^ 2 :=
      pow_le_pow_left₀ (euclNorm_nonneg _) hd 2
    have H := liftedOutput_weights P.D (P.grid.index P.o) P.Y hY P.hS P.V
      P.b' P.J hb hJ hg u hu
    have hm' := H.1 y
    have hh' : ‖P.dirAt u y‖ ≤ spinNoise P.b' / spinNoise P.D.b *
        euclNorm (Q.lift y) ^ 2 := by
      unfold PredictionPoint.dirAt
      rw [P.pole_eq hY]
      exact H.2 y
    change ‖P.D.coords P.output y‖ ≤ P.J * (P.outputSize - 1) *
      (spinNoise P.b' / spinNoise P.D.b) * euclNorm (Q.lift y) ^ 2 at hm'
    constructor
    · change |P.coords (y,j)| ≤ C * P.outputSize * (1 + d) ^ 2
      refine ((PiLp.norm_apply_le (P.D.coords P.output y) j).trans hm').trans ?_
      have h := mul_le_mul hRatio hsq (sq_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2)
      have H' := mul_le_mul_of_nonneg_left h
        (mul_nonneg hJ.le (sub_nonneg.mpr ha))
      have hle : 32 * P.J ≤ C := by dsimp only [C]; linarith only [h₁, h₂, h₃]
      have hsize : P.outputSize - 1 ≤ P.outputSize := by linarith
      have hmono := mul_le_mul hle hsize (sub_nonneg.mpr ha) hC.le
      have hf := mul_le_mul_of_nonneg_right hmono (sq_nonneg (1 + d))
      nlinarith only [H', hf]
    · change |P.dir u (y,j)| ≤ C * P.outputSize * (1 + d) ^ 2
      refine ((PiLp.norm_apply_le (P.dirAt u y) j).trans hh').trans ?_
      have h := mul_le_mul hRatio hsq (sq_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2)
      have hle : (32 : ℝ) ≤ C := by dsimp only [C]; linarith only [h₁, h₂, h₃]
      have hle' := mul_le_mul_of_nonneg_right (hle.trans
        (le_mul_of_one_le_right hC.le ha)) (sq_nonneg (1 + d))
      nlinarith only [h, hle']

end SigmaModel.SpinSource

