module

public import SigmaModel.Proofs.Lift.OneRange.Geometry
public import SigmaModel.Proofs.Lift.OneRange.Cutoff
public import SigmaModel.Proofs.Lift.Range.Proof
public import SigmaModel.Proofs.Lift.Gluing.PredictionFold
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights

/-!
# LiftOneRange
Range and argument dependence of the cut kernel, L3990 and L4018–L4020.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftOneRange

open Tools LiftChordProof LiftGluingProof

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength
local notation "T" => (TorusChain.per X i)
local notation "U" => (TorusChain.per X (i + 1))
local notation "A" => (TorusChain.per (liftAux L D.strength) 0)
local notation "B" => (TorusChain.per (liftAux L D.strength) 1)

/-- The two compatible periods and the scale bounds for the cut kernel. -/
structure RangeGeometry (D : LiftStepData n L) (X : TorusChain) (i : ℕ) : Prop where
  lawful : D.grid.IsLawful
  coarse : (X.per i).IsCoarse D.grid (X.per (i + 1))
  auxCoarse : ((liftAux L D.strength).per 0).IsCoarse D.grid
    ((liftAux L D.strength).per 1)
  log : 16 ≤ Real.log D.strength
  side_le : (D.grid.side : ℝ) ≤ Real.log D.strength

variable (H : RangeGeometry D X i)

include H in
private theorem pow_mono (k m : ℕ) (h : k ≤ m) : s ^ k ≤ s ^ m :=
  pow_le_pow_right₀ (by linarith [H.log]) h

include H in
private theorem side_le_pow (k : ℕ) (hk : 1 ≤ k) : (D.grid.side : ℝ) ≤ s ^ k :=
  H.side_le.trans (by simpa only [pow_one] using pow_mono H 1 k hk)

include H in
private theorem three_pow_le (k m : ℕ) (hk : k + 1 ≤ m) : 3 * s ^ k ≤ s ^ m := by
  calc
    _ ≤ s * s ^ k := mul_le_mul_of_nonneg_right (by linarith [H.log])
      (pow_nonneg (by linarith [H.log]) _)
    _ = s ^ (k + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_mono H _ _ hk

include H in
private theorem pulled_label_near (x : X.Grp i) (j : (liftAux L D.strength).Grp 1)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0
      ((A).proj ((T).lift x - D.grid.mat *ᵥ D.grid.index ((T).lift x))) j ≤ s ^ 11) :
    X.liftParentDist D.grid i x ((U).proj (D.grid.index ((T).lift x) + (B).lift j)) ≤ s ^ 18 := by
  let v := (T).lift x
  let o := D.grid.index v
  let r := v - D.grid.mat *ᵥ o
  have hi : D.grid.index r = 0 := by
    have he := H.lawful.index_add r o
    rw [show r + D.grid.mat *ᵥ o = v by simp [r], show D.grid.index v = o from rfl] at he
    exact add_right_cancel (he.symm.trans (zero_add o).symm)
  have hp : (A).blockOf D.grid B ((A).proj r) = 0 := by
    rw [blockOf_proj H.lawful H.auxCoarse, hi, map_zero]
  have hd := parentDist_lower (liftAux L D.strength) H.lawful 0 H.auxCoarse ((A).proj r) j
  rw [hp] at hd
  have hnorm : (B).dist 0 j = euclNorm ((B).lift j) := by
    simpa only [sub_zero] using SpinContraction.square_dist_eq_lift
      (m := towerSide L (liftAuxSide D.strength) 1 1) 0 j
  rw [hnorm] at hd
  have hd' : euclNorm ((B).lift j) * D.grid.side ≤ s ^ 11 + D.grid.side :=
    hd.trans (add_le_add_left hj _)
  let Y := (U).proj (o + (B).lift j)
  have hdist : (U).dist ((U).proj o) Y ≤ euclNorm ((B).lift j) :=
    ObsTorus.dist_le U (by simp [Y])
  have ht := placeDist_triangle T ((T).sitePlace x) (D.grid.blockPlace ((U).lift ((U).proj o)))
    (D.grid.blockPlace ((U).lift Y))
  rw [block_place_dist H.lawful T U H.coarse] at ht
  have hnear := place_near_parent H.lawful T U H.coarse x
  change (T).placeDist ((T).sitePlace x) (D.grid.blockPlace ((U).lift ((U).proj o))) ≤
    D.grid.side at hnear
  have hmul := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (α := ℝ) D.grid.side)
  have hb := side_le_pow H 11 (by decide)
  rw [parentDist_eq_place X D.grid i H.coarse]
  exact ht.trans (by linarith [three_pow_le H 11 18 (by decide)])

include H in
private theorem correction_fold_zero
    (hzero : ∀ (j : LiftLabel ((liftAux L D.strength).Grp 1) n)
      (z : LiftLabel ((liftAux L D.strength).Grp 0) n),
      s ^ 11 < (liftAux L D.strength).liftParentDist D.grid 0 z.1 j.1 →
      ∀ q V, D.uncutCorrection q V z j = 0)
    (x : LiftLabel (X.Grp i) n) (Y : LiftLabel (X.Grp (i + 1)) n)
    (hfar : s ^ 18 < X.liftParentDist D.grid i x.1 Y.1)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n) :
    (open Classical in
      ∑ j, if (U).proj (D.grid.index ((T).lift x.1) + (B).lift j) = Y.1 then
        D.uncutCorrection q V
          ((A).proj ((T).lift x.1 - D.grid.mat *ᵥ D.grid.index ((T).lift x.1)), x.2)
          (j, Y.2) else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj
  · have hr : s ^ 11 < (liftAux L D.strength).liftParentDist D.grid 0
        ((A).proj ((T).lift x.1 - D.grid.mat *ᵥ D.grid.index ((T).lift x.1))) j := by
      by_contra! hn
      have hnear := pulled_label_near H x.1 j hn
      rw [hj] at hnear
      exact (not_le_of_gt hfar) hnear
    exact hzero (j, Y.2)
      ((A).proj ((T).lift x.1 - D.grid.mat *ᵥ D.grid.index ((T).lift x.1)), x.2) hr q V
  · rfl

include H in
private theorem kernel_zero
    (hzero : ∀ (j : LiftLabel ((liftAux L D.strength).Grp 1) n)
      (z : LiftLabel ((liftAux L D.strength).Grp 0) n),
      s ^ 11 < (liftAux L D.strength).liftParentDist D.grid 0 z.1 j.1 →
      ∀ q V, D.uncutCorrection q V z j = 0)
    (x : LiftLabel (X.Grp i) n) (Y : LiftLabel (X.Grp (i + 1)) n)
    (hfar : s ^ 18 < X.liftParentDist D.grid i x.1 Y.1)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    D.kernel X i q V x Y = 0 := by
  classical
  have hpred := truncated_fold_zero X D.grid i H.lawful D.covariance s
    (side_le_pow H 6 (by decide)) x.1 Y.1
    ((pow_mono H 6 18 (by decide)).trans_lt hfar)
  unfold LiftStepData.kernel
  simp only [Matrix.add_apply, Matrix.of_apply, liftPlaneKernel, hpred, ite_self, zero_add]
  split_ifs with hχ
  · rfl
  · have he := correction_fold_zero H hzero x Y hfar
    rw [he, mul_zero]

include H in
private theorem output_near (x : X.Grp i) {Z : X.Grp (i + 1)}
    (hZ : Z ∈ X.liftBlocks D.grid i x (s ^ 14)) :
    X.liftParentDist D.grid i x Z ≤ s ^ 18 := by
  have h : X.liftParentDist D.grid i x Z ≤ s ^ 14 := by
    simpa only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hZ
  exact h.trans (pow_mono H 14 18 (by decide))

include H in
private theorem input_near (x y : X.Grp i)
    (hy : (T).blockOf D.grid U y ∈ X.liftBlocks D.grid i x (s ^ 14)) :
    (T).dist x y ≤ s ^ 18 := by
  have h : X.liftParentDist D.grid i x ((T).blockOf D.grid U y) ≤ s ^ 14 := by
    simpa only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hy
  have hdist := block_site_dist_le X D.grid i H.lawful H.coarse x y
  have hside := side_le_pow H 14 (by decide)
  exact hdist.trans (by linarith [three_pow_le H 14 18 (by decide)])

include H in
private theorem pole_near (x : X.Grp i) :
    X.liftParentDist D.grid i x ((U).proj (D.grid.index ((T).lift x))) ≤ s ^ 18 := by
  change X.liftParentDist D.grid i x ((T).blockOf D.grid U x) ≤ _
  rw [parentDist_eq_place X D.grid i H.coarse]
  exact (place_near_parent H.lawful T U H.coarse x).trans (side_le_pow H 18 (by decide))

include H in
private theorem kernel_congr (x : LiftLabel (X.Grp i) n) (Y : LiftLabel (X.Grp (i + 1)) n)
    (q q' : Config (X.Grp i) n) (V V' : Config (X.Grp (i + 1)) n)
    (hq : Set.EqOn q q' {y | (T).dist x.1 y ≤ s ^ 18})
    (hV : Set.EqOn V V' {Z | X.liftParentDist D.grid i x.1 Z ≤ s ^ 18}) :
    D.kernel X i q V x Y = D.kernel X i q' V' x Y := by
  classical
  let S := X.liftBlocks D.grid i x.1 (s ^ 14)
  have hqS (y : X.Grp i) (hy : (T).blockOf D.grid U y ∈ S) : q y = q' y :=
    hq (input_near H x.1 y hy)
  have hVS (Z : X.Grp (i + 1)) (hZ : Z ∈ S) : V Z = V' Z :=
    hV (output_near H x.1 hZ)
  have hqB : Set.EqOn q q' (↑(X.liftBlockSites D.grid i S) : Set (X.Grp i)) := by
    intro y hy
    apply hqS
    simpa only [TorusChain.liftBlockSites, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] using hy
  have hcut : X.liftCutoff D.grid D.strength D.nextStrength i x.1 q V =
      X.liftCutoff D.grid D.strength D.nextStrength i x.1 q' V' := by
    unfold TorusChain.liftCutoff
    dsimp only
    rw [patch_chords_congr X D.grid D.strength D.nextStrength i S q q' V V' hqB hVS]
  let v := (T).lift x.1
  let o := D.grid.index v
  let pull (j : (liftAux L D.strength).Grp 1) := (U).proj (o + (B).lift j)
  let W (V : Config (X.Grp (i + 1)) n) :
      Config ((liftAux L D.strength).Grp 1) n :=
    fun j => if pull j ∈ S then V (pull j) else V ((U).proj o)
  have hW : W V = W V' := by
    funext j
    dsimp only [W]
    split_ifs with hj
    · exact hVS _ hj
    · exact hV (pole_near H x.1)
  let Q (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
      Config ((liftAux L D.strength).Grp 0) n :=
    fun y =>
      let a := (T).proj (D.grid.mat *ᵥ o + D.inputLift y)
      if (T).blockOf D.grid U a ∈ S then q a else W V ((A).blockOf D.grid B y)
  have hQ : Q q V = Q q' V' := by
    funext y
    dsimp only [Q]
    split_ifs with hy
    · exact hqS _ hy
    · exact congrFun hW _
  let C (χ : ℝ) (qt : Config ((liftAux L D.strength).Grp 0) n)
      (Vt : Config ((liftAux L D.strength).Grp 1) n) : ℝ :=
    if χ = 0 then 0 else χ * ∑ j, if pull j = Y.1 then
      D.uncutCorrection qt Vt ((A).proj (v - D.grid.mat *ᵥ o), x.2) (j, Y.2) else 0
  let P := liftPlaneKernel (n := n) (foldKernel (T).lift (U).proj
    (liftTruncatedPred D.grid D.covariance s)) x Y
  change P + C (X.liftCutoff D.grid D.strength D.nextStrength i x.1 q V) (Q q V) (W V) =
    P + C (X.liftCutoff D.grid D.strength D.nextStrength i x.1 q' V') (Q q' V') (W V')
  rw [hcut, hQ, hW]

end SigmaModel.LiftOneRange

namespace SigmaModel

open Filter LiftGluingProof

theorem LiftOneRange.proof : LiftOneRange.Stmt := by
  classical
  intro n hn L _ hL φ weights F σpoly Bpoly d Cjet J
  obtain ⟨b₁, hb₁, H₁⟩ := LiftUncutRange.proof n hn L hL φ weights F σpoly Bpoly d Cjet J
  have ht : ∀ᶠ b : ℝ in atTop, 16 ≤ Real.log b ∧ (L : ℝ) ≤ Real.log b := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (16 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (L : ℝ)] with b hb hLb
    exact ⟨hb, hLb⟩
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.mp ht
  refine ⟨max b₁ b₂, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro D hb hJ hlocal hpos X i hperiod
  obtain ⟨hs, hside⟩ := hb₂ D.strength ((le_max_right _ _).trans hb)
  have hgrid := hlocal.1
  have H : LiftOneRange.RangeGeometry D X i :=
    ⟨hlocal.2.1.lawful, hperiod.1, aux_coarse D φ hgrid, hs, by rwa [hgrid]⟩
  have hu := H₁ D ((le_max_left _ _).trans hb) hJ hlocal hpos
  dsimp only at hu ⊢
  intro x Y
  exact ⟨LiftOneRange.kernel_zero H (fun j z => (hu j z).1) x Y,
    LiftOneRange.kernel_congr H x Y⟩

end SigmaModel

