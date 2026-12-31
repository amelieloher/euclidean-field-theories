module

public import SigmaModel.Proofs.Pin.GoodPatch.LocalRead
public import SigmaModel.Proofs.Pin.GoodPatch.Cutoffs

/-! Common completion context in the good-patch residual estimate, L4551–L4557. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinGoodPatch

open LiftGluingProof Tools ObsTorus

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

/-- Deterministic geometry and the strength bounds of the good patch. -/
structure GoodPatch (D : LiftStepData n L) (X : TorusChain) (i : ℕ) where
  H : PatchContext D X i
  wide : 64 ≤ H.s
  x : X.Grp i
  hn : 3 ≤ n
  strength : Real.exp 1 < D.strength
  next : D.strength / 2 ≤ D.nextStrength
  scale : H.s ^ 45 ≤ Real.sqrt D.strength

namespace GoodPatch

variable (P : GoodPatch D X i)

noncomputable abbrev Y := root P.H P.x
noncomputable abbrev v₀ := offset P.H P.x
noncomputable abbrev Q (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :=
  commonQ P.H P.Y q V
noncomputable abbrev W (V : Config (X.Grp (i + 1)) n) := commonW P.H P.Y V

noncomputable abbrev realSite (v : Lattice) := P.H.sourceSite P.Y v
noncomputable abbrev realCoarse (w : Lattice) := P.H.U.proj (P.H.U.lift P.Y + w)

include P in
theorem strength_pos : 0 < D.strength := (Real.exp_pos _).trans P.strength

theorem near_row {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) :
    P.H.T.dist P.x (P.realSite v) ≤ P.H.s ^ 19 := by
  have h : P.H.T.proj (v - P.v₀) = P.realSite v - P.x := by
    rw [← root_site P.H P.x]
    simp only [realSite, PatchContext.sourceSite, map_add, map_sub]
    abel
  have hs : euclNorm (v - P.v₀) ≤ 6 * P.H.s ^ 18 := by
    have hh := euclNorm_add_le v (-P.v₀)
    rw [← sub_eq_add_neg, euclNorm_neg] at hh
    have hl := P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 18 (by decide))
    linarith [offset_norm P.H P.x]
  exact ((ObsTorus.dist_le P.H.T h).trans hs).trans (P.H.pow_mul_le 6 (by linarith [P.H.log]) 18)

theorem root_inj {v w : Lattice} (hv : euclNorm v ≤ P.H.s ^ 19)
    (hw : euclNorm w ≤ P.H.s ^ 19) (he : P.realSite v = P.realSite w) : v = w := by
  apply P.H.short_injective hv hw
  apply add_left_cancel (a := P.H.T.proj (D.grid.mat *ᵥ P.H.U.lift P.Y))
  simpa only [realSite, PatchContext.sourceSite, map_add] using he

theorem patch_coherent {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (S : Finset (X.Grp (i + 1))) (hS : ∀ Z ∈ S,
      (L : ℝ) * P.H.U.dist P.Y Z ≤ P.H.s ^ 24)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s) :
    LiftCoherentPair D (V P.Y) (recvQ P.H P.Y v S q V) (recvW P.H P.Y v S V) := by
  apply coherent_completion P.H P.x _ S q V P.strength_pos P.next P.scale _ hS hg
  have hm : P.H.U.proj (P.H.receiverIndex P.Y v) =
      root P.H (P.realSite v) := rfl
  rw [hm]
  apply local_rootDist P.H P.x _ (P.near_row hv)
  simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (parent_mem P.H _).trans
    (P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 20 (by decide)))

/-- The central completion stays coherent for every pair in the weak good neighbourhood. -/
theorem common_coherent (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s) :
    LiftCoherentPair D (V P.Y) (P.Q q V) (P.W V) := by
  let S := liftGluingBlocks D X i P.Y
  have he : patchOutput P.H (P.H.U.lift P.Y) S V = P.W V := by
    funext j
    unfold patchOutput
    rw [P.H.U.proj_lift]
    rfl
  have hq : patchInput P.H (P.H.U.lift P.Y) S q V = P.Q q V := by
    funext j
    unfold patchInput
    rw [he]
    rfl
  rw [← he, ← hq]
  apply coherent_completion P.H P.x (P.H.U.lift P.Y) (liftGluingBlocks D X i P.Y)
    q V P.strength_pos P.next P.scale _ _ hg
  · rw [P.H.U.proj_lift]
    have hd : P.H.U.dist P.Y P.Y ≤ 0 := by
      simpa [euclNorm] using (ObsTorus.dist_le P.H.U (x := P.Y) (y := P.Y) (z := 0) (by simp))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans (by positivity)
  · intro Z hZ
    have hh : (L : ℝ) * P.H.U.dist Z P.Y ≤ P.H.s ^ 20 := by
      simpa only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hZ
    rw [dist_symm]
    exact hh.trans (P.H.pow_mono 20 24 (by decide))

/-- The pullback for the common completion agrees on the short representatives when
one indicated real spin and the corresponding auxiliary spin are rotated. -/
theorem input_rotation_read (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (v w : Lattice) (hv : euclNorm v ≤ P.H.s ^ 19) (hw : euclNorm w ≤ P.H.s ^ 19)
    (τ : Bg.RotPlane n) (t : ℝ) :
    P.Q (LocScore.siteCurve (P.realSite v) (Bg.planeGenerator τ) q t) V (P.H.A.proj w) =
      LocScore.siteCurve (P.H.A.proj v) (Bg.planeGenerator τ) (P.Q q V) t (P.H.A.proj w) := by
  classical
  change commonQ P.H P.Y _ V _ = _
  have he := P.H.readInput P.Y (LocScore.siteCurve (P.realSite v)
    (Bg.planeGenerator τ) q t) V w hw
  change commonQ P.H P.Y _ V _ = _ at he
  rw [he]
  have hread := P.H.readInput P.Y q V w hw
  change P.Q q V (P.H.A.proj w) = q (P.realSite w) at hread
  have hiff : P.realSite w = P.realSite v ↔ P.H.A.proj w = P.H.A.proj v := by
    constructor
    · intro h
      rw [P.root_inj hw hv h]
    · intro h
      rw [P.H.short_injective_aux hw hv h]
  apply Subtype.ext
  rw [LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew τ),
    LocScore.siteCurve_apply _ (Bg.Harmonics.plane_skew τ)]
  rw [show P.H.T.proj (D.grid.mat *ᵥ P.H.U.lift P.Y + w) = P.realSite w from rfl]
  by_cases hwv : P.H.A.proj w = P.H.A.proj v
  · have h := hiff.mpr hwv
    have hvread := P.H.readInput P.Y q V v hv
    change P.Q q V (P.H.A.proj v) = q (P.realSite v) at hvread
    simp only [h, hwv, ite_true, hvread]
  · simp only [hwv, ite_false, hread, mt hiff.mp hwv]

/-- Transfer the uncut correction from the receiving completion to the central completion. -/
theorem correction_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hRange : UncutRangeAtStep P.H)
    {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s)
    (j : (liftAux L D.strength).Grp 1) (τ η : Bg.RotPlane n) :
    D.uncutCorrection (recvQ P.H P.Y v (P.H.receiverBlocks P.Y v) q V)
      (recvW P.H P.Y v (P.H.receiverBlocks P.Y v) V) (P.H.receiverSite P.Y v, τ) (j, η) =
    D.uncutCorrection (P.Q q V) (P.W V) (P.H.A.proj v, τ)
      (j + P.H.B.proj (D.grid.index v), η) := by
  classical
  let H := P.H
  let S := H.receiverBlocks P.Y v
  let j₀ := H.receiverSite P.Y v
  let e := Equiv.addRight (H.A.proj (D.grid.mat *ᵥ D.grid.index v))
  let f := Equiv.addRight (H.B.proj (D.grid.index v))
  have ht := uncut_translate D hreg hform hcov (by linarith [H.log]) H.auxCoarse
    (D.grid.index v) (P.Q q V) (P.W V) (j₀, τ) (j, η)
  change D.uncutCorrection (P.Q q V ∘ e) (P.W V ∘ f) (j₀, τ) (j, η) =
    D.uncutCorrection (P.Q q V) (P.W V) (j₀ + H.A.proj (D.grid.mat *ᵥ D.grid.index v), τ)
      (j + H.B.proj (D.grid.index v), η) at ht
  rw [H.receiver_translate_site] at ht
  rw [← ht]
  by_cases hf : (liftAux L D.strength).liftParentDist D.grid 0 j₀ j ≤ H.s ^ 11
  · have hs : ∀ Z ∈ S, (L : ℝ) * H.U.dist P.Y Z ≤ H.s ^ 24 := by
      intro Z hZ
      apply local_rootDist H P.x _ (P.near_row hv)
      simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ⊢
      have hz : X.liftParentDist D.grid i (P.realSite v) Z ≤ H.s ^ 14 := by
        simpa only [S, PatchContext.receiverBlocks, TorusChain.liftBlocks,
          Finset.mem_filter, Finset.mem_univ, true_and] using hZ
      exact hz.trans (H.pow_mono 14 20 (by decide))
    have hc := (P.patch_coherent hv S hs q V hg).1
    have hc' : D.chart.IsCoherent (V P.Y) (P.W V ∘ f) :=
      fun k => (P.common_coherent q V hg).1 (f k)
    apply (hRange (j, η) (j₀, τ)).2 (V P.Y) _ _ _ _ hc hc'
    · intro y hy
      change (liftAux L D.strength).liftParentDist D.grid 0 y j ≤ H.s ^ 11 at hy
      apply receiver_input_agrees H P.Y v hv S (by intro a ha; exact ha) q V y
      have h := placeDist_triangle H.A (H.A.sitePlace j₀) (D.grid.blockPlace (H.B.lift j))
        (H.A.sitePlace y)
      rw [site_place_dist, ← LiftChordProof.parentDist_eq_place (liftAux L D.strength)
        D.grid 0 H.auxCoarse, placeDist_symm H.A (D.grid.blockPlace (H.B.lift j)),
        ← LiftChordProof.parentDist_eq_place (liftAux L D.strength) D.grid 0 H.auxCoarse] at h
      exact h.trans ((show _ ≤ 2 * H.s ^ 11 by linarith).trans
        ((H.pow_mul_le 2 (by linarith [H.log]) 11).trans (H.pow_mono 12 13 (by decide))))
    · intro y hy
      change (L : ℝ) * H.B.dist y j ≤ H.s ^ 11 at hy
      apply receiver_output_agrees H P.Y v hv S (by intro a ha; exact ha) V y
      have h := placeDist_triangle H.A (H.A.sitePlace j₀) (D.grid.blockPlace (H.B.lift j))
        (D.grid.blockPlace (H.B.lift y))
      rw [block_place_dist H.lawful H.A H.B H.auxCoarse, H.side,
        ← LiftChordProof.parentDist_eq_place (liftAux L D.strength) D.grid 0 H.auxCoarse,
        ← LiftChordProof.parentDist_eq_place (liftAux L D.strength) D.grid 0 H.auxCoarse,
        dist_symm H.B j y, mul_comm] at h
      exact h.trans ((show _ ≤ 2 * H.s ^ 11 by linarith).trans
        ((H.pow_mul_le 2 (by linarith [H.log]) 11).trans (H.pow_mono 12 13 (by decide))))
  · rw [(hRange (j, η) (j₀, τ)).1 (lt_of_not_ge hf),
      (hRange (j, η) (j₀, τ)).1 (lt_of_not_ge hf)]

theorem index_small_row {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) :
    (L : ℝ) * euclNorm (D.grid.index v) ≤ 20 * P.H.s ^ 18 := by
  have h := P.H.index_bound v
  have hL := P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 18 (by decide))
  linarith

theorem coarse_small_row {w : Lattice} (hw : (L : ℝ) * euclNorm w ≤ 64 * P.H.s ^ 18) :
    (L : ℝ) * euclNorm w ≤ P.H.s ^ 20 := by
  have hc : (64 : ℝ) ≤ P.H.s ^ 2 := by nlinarith [P.H.log]
  exact hw.trans (by
    rw [show P.H.s ^ 20 = P.H.s ^ 2 * P.H.s ^ 18 by ring]
    exact mul_le_mul_of_nonneg_right hc (by positivity))

theorem coarse_rep_inj {w w' : Lattice}
    (hw : (L : ℝ) * euclNorm w ≤ 64 * P.H.s ^ 18)
    (hw' : (L : ℝ) * euclNorm w' ≤ 64 * P.H.s ^ 18)
    (he : P.realCoarse w = P.realCoarse w') : w = w' := by
  have he' : P.H.U.proj (w-w') = 0 := by
    rw [map_sub, sub_eq_zero]
    apply add_left_cancel (a := P.H.U.proj (P.H.U.lift P.Y))
    simpa only [realCoarse, map_add] using he
  have h := mul_le_mul_of_nonneg_left (euclNorm_add_le w (-w')) (by positivity : (0 : ℝ) ≤ L)
  rw [← sub_eq_add_neg, euclNorm_neg] at h
  have hpos : 0 < P.H.s ^ 20 := pow_pos (by linarith [P.H.log]) _
  have hh := P.H.coarse_zero he' (show (L : ℝ) * euclNorm (w-w') < P.H.s ^ 30 from
    (show (L : ℝ) * euclNorm (w-w') ≤ 2 * P.H.s ^ 20 by
      linarith [P.coarse_small_row hw, P.coarse_small_row hw']).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith [P.H.log] : (2 : ℝ) < P.H.s) hpos).trans_le
        (by rw [← pow_succ']; exact P.H.pow_mono 21 30 (by decide))))
  exact sub_eq_zero.mp hh

noncomputable abbrev receiverLabel (v w : Lattice) := P.H.B.proj (w - D.grid.index v)

theorem receiver_label_pull {v w : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18) :
    P.H.receiverPull P.Y v (P.receiverLabel v w) = P.realCoarse w := by
  have hm : (L : ℝ) * euclNorm (w - D.grid.index v) ≤ 64 * P.H.s ^ 18 := by
    have hh := mul_le_mul_of_nonneg_left (euclNorm_add_le w (-D.grid.index v))
      (by positivity : (0 : ℝ) ≤ L)
    rw [← sub_eq_add_neg, euclNorm_neg, mul_add] at hh
    linarith [P.index_small_row hv, pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 18]
  have hl : P.H.B.lift (P.receiverLabel v w) = w - D.grid.index v := by
    apply square_lift_proj
    simpa [PatchContext.B, towerSide] using P.H.coarse_rep_small (P.coarse_small_row hm)
  rw [P.H.receiver_pull, hl]
  congr 2
  abel

theorem receiver_label_shift (v w : Lattice) :
    P.receiverLabel v w + P.H.B.proj (D.grid.index v) = P.H.B.proj w := by
  rw [← map_add, sub_add_cancel]

theorem receiver_label_unique {v w : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (j : (liftAux L D.strength).Grp 1)
    (hp : P.H.receiverPull P.Y v j = P.realCoarse w)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (P.H.receiverSite P.Y v) j ≤
      P.H.s ^ 13) : j = P.receiverLabel v w := by
  let w' := D.grid.index v + P.H.B.lift j
  have hw' : (L : ℝ) * euclNorm w' ≤ 64 * P.H.s ^ 18 := by
    have h := mul_le_mul_of_nonneg_left (euclNorm_add_le (D.grid.index v) (P.H.B.lift j))
      (by positivity : (0 : ℝ) ≤ L)
    dsimp only [w']
    rw [mul_add] at h
    linarith [P.index_small_row hv, receiver_coarse_short P.H P.Y v j hj,
      P.H.pow_mono 13 18 (by decide), pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 18]
  have h := P.coarse_rep_inj hw' (hw.trans (by
    gcongr; norm_num)) ((P.H.receiver_pull P.Y v j).symm.trans hp)
  have he : P.H.B.proj w' = P.H.B.proj w := congrArg P.H.B.proj h
  simp only [w', map_add, P.H.B.proj_lift] at he
  rw [receiverLabel, map_sub, ← he]
  abel

/-- The compensated prediction agrees on matching short representatives. -/
theorem prediction_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    {v w : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (τ η : Bg.RotPlane n) :
    liftPlaneKernel (foldKernel P.H.T.lift P.H.U.proj
      (liftTruncatedPred D.grid D.covariance P.H.s)) (P.realSite v, τ) (P.realCoarse w, η) =
    D.chartPrediction (P.Q q V) (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η) := by
  let H := P.H
  let r := v - D.grid.mat *ᵥ w
  have hn := euclNorm_add_le v (-(D.grid.mat *ᵥ w))
  rw [← sub_eq_add_neg, euclNorm_neg, norm_mat H.lawful, H.side] at hn
  have hc := LiftFlat.centreDist_add_le D.grid 0 r 0
  rw [zero_add] at hc
  have h₀ := (IndexSpread.proof D.grid H.lawful 0 0).2.1
  rw [H.lawful.origin, H.side] at h₀
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 18 (by decide))
  have hbound : D.grid.centreDist r 0 + H.s ^ 6 ≤ 38 * H.s ^ 18 := by
    dsimp [r] at hc ⊢
    linarith [H.pow_mono 6 18 (by decide)]
  have hsmall : D.grid.centreDist r 0 + H.s ^ 6 < H.s ^ 30 := by
    have hp : (38 : ℝ) < H.s ^ 2 := by nlinarith [H.log]
    exact hbound.trans_lt ((mul_lt_mul_of_pos_right hp (pow_pos (by linarith [H.log]) _)).trans_le
      (by rw [← pow_add]; exact H.pow_mono 20 30 (by decide)))
  have hside : (D.grid.side : ℝ) ≤ H.s ^ 6 := by
    rw [H.side]
    exact H.side_le_log.trans (by simpa using H.pow_mono 1 6 (by decide))
  have hr := fold_source H.lawful H.T H.U H.coarse D.covariance H.s (H.s ^ 30) H.long
    hside r (H.U.lift P.Y + w) hsmall (truncated_translate D hreg hform hcov)
  have ha := fold_source H.lawful H.A H.B H.auxCoarse D.covariance H.s (H.s ^ 30)
    (aux_long D (by linarith [H.log])) hside r w hsmall
    (truncated_translate D hreg hform hcov)
  have he : D.grid.mat *ᵥ w + r = v := by dsimp [r]; abel
  rw [Matrix.mulVec_add, add_assoc, he] at hr
  rw [he] at ha
  simp only [liftPlaneKernel, LiftStepData.chartPrediction, Matrix.of_apply]
  rw [show P.realSite v = H.T.proj (D.grid.mat *ᵥ H.U.lift P.Y + v) from rfl,
    show P.realCoarse w = H.U.proj (H.U.lift P.Y + w) from rfl, hr, ha]

/-- A cut column coefficient on the weak good neighbourhood: the only discrepancy
from the common uncut coefficient is the receiving cutoff. -/
theorem kernel_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance) (hRange : UncutRangeAtStep P.H)
    {v w : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hw : (L : ℝ) * euclNorm w ≤ 32 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s) (τ η : Bg.RotPlane n) :
    D.kernel X i q V (P.realSite v, τ) (P.realCoarse w, η) =
    D.chartPrediction (P.Q q V) (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η) +
      X.liftCutoff D.grid D.strength D.nextStrength i (P.realSite v) q V *
      D.uncutCorrection (P.Q q V) (P.W V) (P.H.A.proj v, τ) (P.H.B.proj w, η) := by
  classical
  let H := P.H
  let χ := X.liftCutoff D.grid D.strength D.nextStrength i (P.realSite v) q V
  have hp := P.prediction_glue hreg hform hcov hv hw q V τ η
  by_cases hχ : χ = 0
  · unfold LiftStepData.kernel
    dsimp only [Matrix.add_apply, Matrix.of_apply]
    simp only [show X.liftCutoff D.grid D.strength D.nextStrength i (P.realSite v) q V = 0
      from hχ, zero_mul, add_zero, ite_true]
    exact hp
  · rw [show D.kernel X i q V (P.realSite v, τ) (P.realCoarse w, η) =
      liftPlaneKernel (foldKernel H.T.lift H.U.proj
        (liftTruncatedPred D.grid D.covariance H.s)) (P.realSite v, τ) (P.realCoarse w, η) +
      χ * ∑ j, if H.receiverPull P.Y v j = P.realCoarse w then
        D.uncutCorrection (recvQ H P.Y v (H.receiverBlocks P.Y v) q V)
          (recvW H P.Y v (H.receiverBlocks P.Y v) V) (H.receiverSite P.Y v, τ) (j, η)
        else 0 by unfold LiftStepData.kernel; dsimp only [Matrix.add_apply, Matrix.of_apply];
                  rw [ite_eq_right hχ]; rfl, hp]
    congr 2
    rw [Finset.sum_eq_single (P.receiverLabel v w)]
    · rw [ite_eq_left (P.receiver_label_pull hv hw),
        P.correction_glue hreg hform hcov hRange hv q V hg,
        P.receiver_label_shift]
    · intro j _ hj
      split_ifs with hpull
      · apply (hRange (j, η) (H.receiverSite P.Y v, τ)).1
        by_contra! hnear
        exact hj (P.receiver_label_unique hv hw j hpull
          (hnear.trans (H.pow_mono 11 13 (by decide))))
      · rfl
    · simp

end GoodPatch
end SigmaModel.PinGoodPatch
