module

public import SigmaModel.Proofs.Pin.Patch.Formula
public import SigmaModel.Proofs.Lift.OneRange.Geometry
public import SigmaModel.Proofs.Lift.OneRange.Cutoff
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights

/-! PinPatchTensor, L4517–L4526: range and dependence of the folded coefficients. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix
open Tools LiftOneProof LiftChordProof LiftOneRange

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength

structure Geometry (D : LiftStepData n L) (X : TorusChain) (i : ℕ) : Prop where
  lawful : D.grid.IsLawful
  coarse : (X.per i).IsCoarse D.grid (X.per (i + 1))
  auxCoarse : ((liftAux L D.strength).per 0).IsCoarse D.grid
    ((liftAux L D.strength).per 1)
  log : 16 ≤ Real.log D.strength
  side_le : (D.grid.side : ℝ) ≤ Real.log D.strength

variable (H : Geometry D X i)

include H in
theorem pow_mono (a b : ℕ) (h : a ≤ b) : s ^ a ≤ s ^ b :=
  pow_le_pow_right₀ (by linarith [H.log]) h

include H in
theorem side_le_pow (a : ℕ) (ha : 1 ≤ a) : (D.grid.side : ℝ) ≤ s ^ a :=
  H.side_le.trans (by simpa only [pow_one] using pow_mono H 1 a ha)

include H in
theorem three_pow_le (a b : ℕ) (h : a + 1 ≤ b) : 3 * s ^ a ≤ s ^ b := by
  calc
    _ ≤ s * s ^ a := mul_le_mul_of_nonneg_right (by linarith [H.log])
      (pow_nonneg (by linarith [H.log]) _)
    _ = s ^ (a + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_mono H _ _ h

include H in
theorem output_near (x y : X.Grp i) (hd : (X.per i).dist x y ≤ s ^ 13)
    {Z : X.Grp (i + 1)} (hZ : Z ∈ blocks D X i x y) :
    X.liftParentDist D.grid i x Z ≤ 2 * s ^ 20 := by
  classical
  have hz : X.liftParentDist D.grid i x Z ≤ s ^ 20 ∨
      X.liftParentDist D.grid i y Z ≤ s ^ 20 := by
    simpa [blocks, TorusChain.liftBlocks] using hZ
  rcases hz with h | h
  · linarith [show 0 ≤ s ^ 20 by positivity]
  · exact (parentDist_triangle X D.grid i H.coarse x y Z).trans
      (by linarith [pow_mono H 13 20 (by decide)])

include H in
theorem input_near (x y : X.Grp i) (hd : (X.per i).dist x y ≤ s ^ 13)
    (z : X.Grp i)
    (hz : (X.per i).blockOf D.grid (X.per (i + 1)) z ∈ blocks D X i x y) :
    (X.per i).dist x z ≤ s ^ 22 := by
  have h := output_near H x y hd hz
  have hb := block_site_dist_le X D.grid i H.lawful H.coarse x z
  have hs := side_le_pow H 20 (by decide)
  exact hb.trans (by linarith [three_pow_le H 20 22 (by decide)])

include H in
theorem pole_near (x : X.Grp i) :
    X.liftParentDist D.grid i x ((X.per (i + 1)).proj (anchor D X i x)) ≤ s ^ 22 := by
  change X.liftParentDist D.grid i x ((X.per i).blockOf D.grid (X.per (i + 1)) x) ≤ _
  rw [parentDist_eq_place X D.grid i H.coarse]
  exact (place_near_parent H.lawful _ _ H.coarse x).trans (side_le_pow H 22 (by decide))

include H in
theorem entry_congr (order : ℕ) (S : PinSource (X.Grp (i + 1)) n)
    (x y : LiftLabel (X.Grp i) n) (q q' : Config (X.Grp i) n)
    (V V' : Config (X.Grp (i + 1)) n)
    (hq : Set.EqOn q q' {z | (X.per i).dist x.1 z ≤ s ^ 22})
    (hV : Set.EqOn V V' {z | X.liftParentDist D.grid i x.1 z ≤ s ^ 22}) :
    D.pinLocalTensor order X i q V S x y = D.pinLocalTensor order X i q' V' S x y := by
  classical
  rw [entry, entry]
  split_ifs with hd
  · rfl
  have hd' := le_of_not_gt hd
  have hVS (Z : X.Grp (i + 1)) (hZ : Z ∈ blocks D X i x.1 y.1) : V Z = V' Z :=
    hV ((output_near H x.1 y.1 hd' hZ).trans
      (by linarith [three_pow_le H 20 22 (by decide),
        show 0 ≤ s ^ 20 by positivity]))
  have hqS (z : X.Grp i)
      (hz : (X.per i).blockOf D.grid (X.per (i + 1)) z ∈ blocks D X i x.1 y.1) :
      q z = q' z := hq (input_near H x.1 y.1 hd' z hz)
  have hqB : Set.EqOn q q' (↑(X.liftBlockSites D.grid i (blocks D X i x.1 y.1)) :
      Set (X.Grp i)) := by
    intro z hz
    apply hqS
    simpa only [TorusChain.liftBlockSites, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] using hz
  have hcut : D.pinCutoff X i x.1 y.1 (s ^ 20) s (2 * s) q V =
      D.pinCutoff X i x.1 y.1 (s ^ 20) s (2 * s) q' V' := by
    unfold LiftStepData.pinCutoff
    change (∏ a, Bg.descendingCutoff _ _ (X.liftPatchChords D.grid D.strength
      D.nextStrength i (blocks D X i x.1 y.1) q V a ^ 2)) = _
    rw [patch_chords_congr X D.grid D.strength D.nextStrength i _ q q' V V' hqB hVS]
    rfl
  have hW : completeV D X i x.1 y.1 V = completeV D X i x.1 y.1 V' := by
    funext j
    unfold completeV
    split_ifs with hj
    · exact hVS _ hj
    · exact hV (pole_near H x.1)
  have hQ : completeQ D X i x.1 y.1 q V = completeQ D X i x.1 y.1 q' V' := by
    funext j
    unfold completeQ
    split_ifs with hj
    · exact hqS _ hj
    · exact congrFun hW _
  rw [hcut, hW, hQ]

include H in
theorem pulled_label_near (x : X.Grp i) (j : AuxCoarse D)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (auxAnchor D X i x) j ≤ s ^ 13) :
    X.liftParentDist D.grid i x (pull D X i x j) ≤ s ^ 22 := by
  let A := (liftAux L D.strength).per 0
  let B := (liftAux L D.strength).per 1
  let v := (X.per i).lift x
  let o := D.grid.index v
  let r := v - D.grid.mat *ᵥ o
  have hi : D.grid.index r = 0 := by
    have he := H.lawful.index_add r o
    rw [show r + D.grid.mat *ᵥ o = v by simp [r], show D.grid.index v = o from rfl] at he
    exact add_right_cancel (he.symm.trans (zero_add o).symm)
  have hp : A.blockOf D.grid B (A.proj r) = 0 := by
    rw [blockOf_proj H.lawful H.auxCoarse, hi, map_zero]
  have hd := parentDist_lower (liftAux L D.strength) H.lawful 0 H.auxCoarse (A.proj r) j
  rw [hp] at hd
  have hnorm : B.dist 0 j = euclNorm (B.lift j) := by
    simpa only [sub_zero] using SpinContraction.square_dist_eq_lift
      (m := towerSide L (liftAuxSide D.strength) 1 1) 0 j
  rw [hnorm] at hd
  have hd' : euclNorm (B.lift j) * D.grid.side ≤ s ^ 13 + D.grid.side :=
    hd.trans (add_le_add_left hj _)
  let Y := pull D X i x j
  let T := X.per i
  let U := X.per (i + 1)
  have hdist : U.dist (U.proj o) Y ≤ euclNorm (B.lift j) :=
    ObsTorus.dist_le U (by
      change U.proj (B.lift j) = U.proj (o + B.lift j) - U.proj o
      rw [map_add]
      abel)
  have ht := placeDist_triangle T (T.sitePlace x) (D.grid.blockPlace (U.lift (U.proj o)))
    (D.grid.blockPlace (U.lift Y))
  rw [block_place_dist H.lawful T U H.coarse] at ht
  have hnear := place_near_parent H.lawful T U H.coarse x
  change T.placeDist (T.sitePlace x) (D.grid.blockPlace (U.lift (U.proj o))) ≤
    D.grid.side at hnear
  have hmul := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (α := ℝ) D.grid.side)
  have hb := side_le_pow H 13 (by decide)
  rw [parentDist_eq_place X D.grid i H.coarse]
  exact ht.trans (by linarith [three_pow_le H 13 22 (by decide)])

end

end SigmaModel.PinPatch
