module

public import SigmaModel.Proofs.Lift.Gluing.ActionGeometry
public import SigmaModel.Proofs.Lift.Gluing.CutoffDerivative
public import SigmaModel.Statements.Pin.Local

/-! Patch geometry for the good-event comparison in PinGoodPatchResidual, L4551–L4557. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinGoodPatch

open LiftGluingProof LiftGluingTools Tools ObsTorus

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

/-- Restricting a patch preserves a uniform nonnegative bound for its chords. -/
theorem patch_chords_mono (g : StepGrid) (b b' : ℝ) (S S' : Finset (X.Grp (i + 1)))
    (hSS : S' ⊆ S) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (r : ℝ) (hr : 0 ≤ r)
    (hgood : ∀ e, X.liftPatchChords g b b' i S q V e ≤ r) :
    ∀ e, X.liftPatchChords g b b' i S' q V e ≤ r := by
  classical
  have hsites : X.liftBlockSites g i S' ⊆ X.liftBlockSites g i S := by
    intro x hx
    simp only [TorusChain.liftBlockSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hSS hx
  intro e
  have h := hgood e
  rcases e with e | e | x <;> simp only [TorusChain.liftPatchChords] at h ⊢
  · split_ifs with he
    · simpa only [he, hsites he.1, hsites he.2, and_self, ite_true] using h
    · exact hr
  · split_ifs with he
    · simpa only [he, hSS he.1, hSS he.2, and_self, ite_true] using h
    · exact hr
  · split_ifs with he
    · simpa only [he, hsites he, ite_true] using h
    · exact hr

variable (H : PatchContext D X i)

noncomputable abbrev root (x : X.Grp i) := H.T.blockOf D.grid H.U x

noncomputable abbrev offset (x : X.Grp i) :=
  H.T.lift x - D.grid.mat *ᵥ D.grid.index (H.T.lift x)

theorem offset_centre (x : X.Grp i) : D.grid.centreDist (offset H x) 0 ≤ L := by
  have h := (IndexSpread.proof D.grid H.lawful (H.T.lift x) (H.T.lift x)).2.1
  have he := LiftFlat.centreDist_shift D.grid (offset H x) 0 (D.grid.index (H.T.lift x))
  rw [show offset H x + D.grid.mat *ᵥ D.grid.index (H.T.lift x) = H.T.lift x
    by exact sub_add_cancel _ _, zero_add] at he
  rw [he, H.side] at h
  exact h

theorem offset_norm (x : X.Grp i) : euclNorm (offset H x) ≤ 2 * (L : ℝ) := by
  have h := centre_norm_le D.grid H.lawful (offset H x)
  rw [H.side] at h
  linarith [offset_centre H x]

theorem root_site (x : X.Grp i) : H.sourceSite (root H x) (offset H x) = x := by
  have hy : root H x = H.U.proj (D.grid.index (H.T.lift x)) := rfl
  change H.T.proj (D.grid.mat *ᵥ H.U.lift (root H x) + offset H x) = x
  rw [← show H.T.siteOf D.grid H.U (root H x) (offset H x) =
    H.T.proj (D.grid.mat *ᵥ H.U.lift (root H x) + offset H x) from rfl,
    hy, siteOf_rep H.T H.U H.coarse]
  change H.T.proj (D.grid.mat *ᵥ D.grid.index (H.T.lift x) +
    (H.T.lift x - D.grid.mat *ᵥ D.grid.index (H.T.lift x))) = x
  rw [show D.grid.mat *ᵥ D.grid.index (H.T.lift x) +
    (H.T.lift x - D.grid.mat *ᵥ D.grid.index (H.T.lift x)) = H.T.lift x by abel,
    H.T.proj_lift]

theorem parentDist_root (x : X.Grp i) (Z : X.Grp (i + 1)) :
    X.liftParentDist D.grid i x Z ≤ (L : ℝ) * H.U.dist (root H x) Z + L := by
  rw [LiftChordProof.parentDist_eq_place X D.grid i H.coarse]
  have h := placeDist_triangle H.T (H.T.sitePlace x)
    (D.grid.blockPlace (H.U.lift (root H x))) (D.grid.blockPlace (H.U.lift Z))
  rw [block_place_dist H.lawful H.T H.U H.coarse, H.side] at h
  have h' := place_near_parent H.lawful H.T H.U H.coarse x
  rw [H.side] at h'
  exact h.trans (by linarith)

theorem rootDist_le (x : X.Grp i) (Z : X.Grp (i + 1)) :
    (L : ℝ) * H.U.dist (root H x) Z ≤ X.liftParentDist D.grid i x Z + L := by
  have h := LiftChordProof.parentDist_lower X H.lawful i H.coarse x Z
  rw [H.side, mul_comm] at h
  exact h

theorem parent_mem (x : X.Grp i) :
    X.liftParentDist D.grid i x (root H x) ≤ L := by
  have h := parentDist_root H x (root H x)
  have hd : H.U.dist (root H x) (root H x) = 0 := le_antisymm
    (by simpa [euclNorm] using (ObsTorus.dist_le H.U (x := root H x) (y := root H x)
      (z := 0) (by simp)))
    (dist_nonneg _ _ _)
  simpa [hd] using h

noncomputable abbrev goodBlocks (x : X.Grp i) :=
  X.liftBlocks D.grid i x (H.s ^ 25)

theorem in_good_of_rootDist (x : X.Grp i) (Z : X.Grp (i + 1))
    (hZ : (L : ℝ) * H.U.dist (root H x) Z ≤ H.s ^ 24) :
    Z ∈ goodBlocks H x := by
  simp only [goodBlocks, TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 24 (by decide))
  exact (parentDist_root H x Z).trans
    ((show (L : ℝ) * H.U.dist (root H x) Z + L ≤ 2 * H.s ^ 24 by linarith).trans
      (H.pow_mul_le 2 (by linarith [H.log]) 24))

theorem common_subset (x : X.Grp i) :
    liftGluingBlocks D X i (root H x) ⊆ goodBlocks H x := by
  intro Z hZ
  apply in_good_of_rootDist H x Z
  have hh : (L : ℝ) * H.U.dist Z (root H x) ≤ H.s ^ 20 := by
    simpa only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hZ
  rw [dist_symm]
  exact hh.trans (H.pow_mono 20 24 (by decide))

/-- The two-site tensor patch and all one-site lift patches at nearby sites are contained
in the large good neighbourhood. -/
theorem local_subset (x y : X.Grp i) (hy : H.T.dist x y ≤ H.s ^ 19) :
    X.liftBlocks D.grid i y (H.s ^ 20) ⊆ goodBlocks H x := by
  intro Z hZ
  have hz : X.liftParentDist D.grid i y Z ≤ H.s ^ 20 := by
    simpa only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hZ
  simp only [goodBlocks, TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (parentDist_triangle X D.grid i H.coarse x y Z).trans
    ((show H.T.dist x y + X.liftParentDist D.grid i y Z ≤ 2 * H.s ^ 20 by
      linarith [H.pow_mono 19 20 (by decide)]).trans
      ((H.pow_mul_le 2 (by linarith [H.log]) 20).trans (H.pow_mono 21 25 (by decide))))

theorem local_rootDist (x y : X.Grp i) (hy : H.T.dist x y ≤ H.s ^ 19)
    (Z : X.Grp (i + 1)) (hZ : Z ∈ X.liftBlocks D.grid i y (H.s ^ 20)) :
    (L : ℝ) * H.U.dist (root H x) Z ≤ H.s ^ 24 := by
  have hz : X.liftParentDist D.grid i y Z ≤ H.s ^ 20 := by
    simpa only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hZ
  have h := parentDist_triangle X D.grid i H.coarse x y Z
  have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 20 (by decide))
  exact (rootDist_le H x Z).trans
    ((show X.liftParentDist D.grid i x Z + L ≤ 3 * H.s ^ 20 by
      linarith [H.pow_mono 19 20 (by decide)]).trans
      ((H.pow_mul_le 3 (by linarith [H.log]) 20).trans (H.pow_mono 21 24 (by decide))))

/-- Output chord bound throughout the coarse ball contained in the good patch.
The bound allows the factor two needed for a neighbourhood of the good configuration. -/
theorem output_small (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (hb : 0 < D.strength)
    (hnext : D.strength / 2 ≤ D.nextStrength)
    (hgood : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i (goodBlocks H x)
      q V e ≤ 2 * H.s) (Z : X.Grp (i + 1))
    (hZ : (L : ℝ) * H.U.dist (root H x) Z ≤ H.s ^ 24) :
    Real.sqrt D.strength * ‖(V Z : Amb n) - V (root H x)‖ ≤ H.s ^ 27 := by
  classical
  let Y := root H x
  let r := H.s ^ 24 / L
  let u := 2 * H.s / Real.sqrt D.nextStrength
  let f := fun z : Lattice => (V (H.U.proj z + Y) : Amb n)
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hb' : 0 < D.nextStrength := by linarith
  have hs : 0 ≤ H.s := by linarith [H.log]
  have hu : 0 ≤ u := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hmem (z : Lattice) (hz : euclNorm z ≤ r) :
      H.U.proj z + Y ∈ goodBlocks H x := by
    apply in_good_of_rootDist H x
    have hd : H.U.dist Y (H.U.proj z + Y) ≤ euclNorm z :=
      ObsTorus.dist_le H.U (by simp)
    exact (mul_le_mul_of_nonneg_left (hd.trans hz) hL.le).trans_eq
      (by dsimp [r]; field_simp)
  obtain ⟨z, hz, hd⟩ := ObsTorus.exists_shortest H.U Y Z
  have hz' : euclNorm z ≤ r := by
    rw [hd]
    exact (le_div_iff₀ hL).2 (by linarith)
  have hf (v : Lattice) (μ : Fin 2) (hv : euclNorm v ≤ r)
      (hvt : euclNorm (v + unitStep μ) ≤ r) :
      ‖f (v + unitStep μ) - f v‖ ≤ u := by
    let e : EdgeOf (X.Grp (i + 1)) := (H.U.proj v + Y, μ)
    have he : e.1 ∈ goodBlocks H x := hmem v hv
    have het : H.U.tip e = H.U.proj (v + unitStep μ) + Y := by
      simp only [e, Periods.tip, Periods.step, map_add]
      abel
    have he' := het.symm ▸ hmem _ hvt
    have hh := hgood (.inr (.inl e))
    change (if e.1 ∈ goodBlocks H x ∧ H.U.tip e ∈ goodBlocks H x then
      Real.sqrt D.nextStrength * ‖H.U.diff V e‖ else 0) ≤ _ at hh
    simp only [he, he', and_self, ite_true] at hh
    change Real.sqrt D.nextStrength * ‖(V (H.U.tip e) : Amb n) - V e.1‖ ≤ _ at hh
    rw [het] at hh
    exact (le_div_iff₀ (Real.sqrt_pos.2 hb')).2 (by simpa [f, e, mul_comm] using hh)
  have hn := ball_chord f 0 z (R := r) (u := u) hu
    (by simpa using hz') (fun v μ hv hvt => hf v μ (by simpa using hv)
      (by simpa using hvt))
  have hstep : (stepNorm (z - 0) : ℝ) ≤ 2 * r := by
    simpa using (DriftHighPrediction.stepNorm_le_two_eucl z).trans
      (mul_le_mul_of_nonneg_left hz' (by norm_num))
  have he : H.U.proj z + Y = Z := by rw [hz]; abel
  have hdist : ‖(V Z : Amb n) - V Y‖ ≤ u * (2 * r) := by
    simpa [f, he] using hn.trans (mul_le_mul_of_nonneg_left hstep hu)
  have hsqrt : Real.sqrt D.strength ≤ 2 * Real.sqrt D.nextStrength := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hb'.le]
    nlinarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  calc
    _ ≤ (2 * Real.sqrt D.nextStrength) * (u * (2 * r)) :=
      mul_le_mul hsqrt hdist (norm_nonneg _) (by positivity)
    _ = 8 * H.s * (H.s ^ 24 / L) := by dsimp [u, r]; field_simp; ring
    _ ≤ 8 * H.s * H.s ^ 24 :=
      mul_le_mul_of_nonneg_left (div_le_self (by positivity) hL1) (by positivity)
    _ = 8 * H.s ^ 25 := by ring
    _ ≤ _ := (H.pow_mul_le 8 (by linarith [H.log]) 25).trans (H.pow_mono 26 27 (by decide))

/-- Complete an auxiliary output on an arbitrary set of full blocks about a lattice anchor. -/
@[expose] noncomputable def patchOutput (o : Lattice) (S : Finset (X.Grp (i + 1)))
    (V : Config (X.Grp (i + 1)) n) : Config ((liftAux L D.strength).Grp 1) n :=
  open Classical in
  fun j => if H.U.proj (o + H.B.lift j) ∈ S then V (H.U.proj (o + H.B.lift j))
    else V (H.U.proj o)

/-- Complete the input by setting every child outside the selected blocks equal to its parent. -/
@[expose] noncomputable def patchInput (o : Lattice) (S : Finset (X.Grp (i + 1)))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    Config ((liftAux L D.strength).Grp 0) n :=
  open Classical in
  fun j =>
    let a := H.T.proj (D.grid.mat *ᵥ o + D.inputLift j)
    if H.T.blockOf D.grid H.U a ∈ S then q a
    else patchOutput H o S V (D.chart.parent j)

theorem parent_small (x : X.Grp i) (o : Lattice) (S : Finset (X.Grp (i + 1)))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hS : S ⊆ goodBlocks H x)
    (hgood : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i (goodBlocks H x)
      q V e ≤ 2 * H.s) (j : (liftAux L D.strength).Grp 0) :
    Real.sqrt D.strength * ‖(patchInput H o S q V j : Amb n) -
      patchOutput H o S V (D.chart.parent j)‖ ≤ 2 * H.s := by
  classical
  let a := H.T.proj (D.grid.mat *ᵥ o + D.inputLift j)
  let Y := H.T.blockOf D.grid H.U a
  have hp := parent_pull D X i H.lawful H.coarse o j
  change Y = _ at hp
  by_cases hm : Y ∈ S
  · have hq : patchInput H o S q V j = q a := by
      change (if Y ∈ S then q a else patchOutput H o S V (D.chart.parent j)) = q a
      rw [ite_eq_left hm]
    have hv : patchOutput H o S V (D.chart.parent j) = V Y := by
      simp [patchOutput, ← hp, hm]
    rw [hq, hv]
    have h := hgood (.inr (.inr a))
    have ha : a ∈ X.liftBlockSites D.grid i (goodBlocks H x) := by
      simpa only [TorusChain.liftBlockSites, Finset.mem_filter, Finset.mem_univ, true_and]
        using hS hm
    simpa [TorusChain.liftPatchChords, TorusChain.liftParentChord, ha, Y] using h
  · have hq : patchInput H o S q V j = patchOutput H o S V (D.chart.parent j) := by
      change (if Y ∈ S then q a else patchOutput H o S V (D.chart.parent j)) = _
      rw [ite_eq_right hm]
    rw [hq, sub_self, norm_zero, mul_zero]
    linarith [H.log]

/-- Positive parent charts and the common output chart on any of the smaller completions. -/
theorem coherent_completion (x : X.Grp i) (o : Lattice) (S : Finset (X.Grp (i + 1)))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hb : 0 < D.strength) (hnext : D.strength / 2 ≤ D.nextStrength)
    (hsize : H.s ^ 45 ≤ Real.sqrt D.strength)
    (hor : (L : ℝ) * H.U.dist (root H x) (H.U.proj o) ≤ H.s ^ 24)
    (hS : ∀ Z ∈ S, (L : ℝ) * H.U.dist (root H x) Z ≤ H.s ^ 24)
    (hgood : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i (goodBlocks H x)
      q V e ≤ 2 * H.s) :
    LiftCoherentPair D (V (root H x)) (patchInput H o S q V) (patchOutput H o S V) := by
  classical
  let W := patchOutput H o S V
  let Q := patchInput H o S q V
  let e := V (root H x)
  have hP (v w : Sph n) {r : ℝ} (hr : r ≤ Real.sqrt D.strength)
      (h : Real.sqrt D.strength * ‖(w : Amb n) - v‖ ≤ r) :
      0 < inner ℝ (v : Amb n) (w : Amb n) ∧
      ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (v : Amb n) (w : Amb n)‖ ≤ r := by
    have hsqrt := Real.sqrt_pos.2 hb
    have hc : ‖(w : Amb n) - v‖ ≤ 1 := by
      apply le_of_mul_le_mul_left _ hsqrt
      rw [mul_one]
      exact h.trans hr
    refine ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (inner_ge_half_of_chord v w hc), ?_⟩
    simpa only [spinNoise, inv_inv, LocScore.chartCoord] using
      (chartCoord_norm_le_chord D.strength v w).trans h
  have hout (j : (liftAux L D.strength).Grp 1) :
      Real.sqrt D.strength * ‖(W j : Amb n) - e‖ ≤ H.s ^ 45 := by
    unfold W patchOutput
    split_ifs with hj
    · exact (output_small H x q V hb hnext hgood _ (hS _ hj)).trans
        (H.pow_mono 27 45 (by decide))
    · exact (output_small H x q V hb hnext hgood _ hor).trans
        (H.pow_mono 27 45 (by decide))
  have hr : 2 * H.s ≤ Real.sqrt D.strength := by
    simpa only [pow_one] using (((H.pow_mul_le 2 (by linarith [H.log]) 1).trans
      (H.pow_mono 2 45 (by decide))).trans hsize)
  have hpar (j : (liftAux L D.strength).Grp 0) :=
    hP (W (D.chart.parent j)) (Q j) hr
      (parent_small H x o S q V (fun Z hz => in_good_of_rootDist H x Z (hS Z hz)) hgood j)
  refine ⟨fun j => hP e (W j) hsize (hout j), fun j => (hpar j).1, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖((spinNoise D.strength)⁻¹ • Bg.spinProj (W (D.chart.parent j.1) : Amb n)
    (Q j.1 : Amb n) : Amb n) j.2‖ ≤ _
  refine (PiLp.norm_apply_le _ _).trans ((hpar j.1).2.trans ?_)
  have hh : H.s ≤ H.s ^ 60 := by simpa only [pow_one] using H.pow_mono 1 60 (by decide)
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end SigmaModel.PinGoodPatch
