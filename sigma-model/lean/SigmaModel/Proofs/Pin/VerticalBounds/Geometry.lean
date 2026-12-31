module

public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Proofs.Lift.Edge.Geometry
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-! Chord paths and cutoff geometry for PinVerticalBounds, L4610–L4631. -/

public section

open scoped Matrix
namespace SigmaModel.PinVerticalProof

open LiftEdge Tools

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (M : Patch D X i)

abbrev parent (x : X.Grp i) := M.T.blockOf D.grid M.U x
abbrev radius (x : X.Grp i) (Y : X.Grp (i + 1)) := M.U.dist (parent M x) Y
abbrev prediction := foldKernel M.T.lift M.U.proj (liftTruncatedPred D.grid D.covariance M.s)

omit [NeZero L] in
theorem cutoff_bounds (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) :
    let χ := D.pinCutoff X i x x (M.s ^ 26) (M.s / 3) (M.s / 2) q V
    (0 ≤ χ ∧ χ ≤ 1) ∧
    (χ ≠ 0 → ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x (M.s ^ 26)) q V e < M.s / 2) := by
  classical
  intro χ
  have hs : 0 < M.s := by linarith [M.log]
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, hrange, _, hzero, _⟩ := hcut ((M.s / 3) ^ 2) ((M.s / 2) ^ 2) (by nlinarith)
  change _ ∧ (χ ≠ 0 → _)
  have he : χ = ∏ e, Bg.descendingCutoff ((M.s / 3) ^ 2) ((M.s / 2) ^ 2)
      (X.liftPatchChords D.grid D.strength D.nextStrength i
        (X.liftBlocks D.grid i x (M.s ^ 26)) q V e ^ 2) := by
    simp [χ, LiftStepData.pinCutoff]
  rw [he]
  refine ⟨⟨Finset.prod_nonneg (fun e _ => (hrange _).1),
    Finset.prod_le_one₀ (fun e _ => (hrange _).1) (fun e _ => (hrange _).2)⟩, ?_⟩
  intro hc e
  by_contra! h
  exact hc (Finset.prod_eq_zero (Finset.mem_univ e)
    (hzero _ (pow_le_pow_left₀ (by positivity) h 2)))

omit [NeZero L] in
theorem cutoff_chord_small (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n)
    (hχ : D.pinCutoff X i x x (M.s ^ 26) (M.s / 3) (M.s / 2) q V ≠ 0)
    {r : ℕ} (hr : r ≤ 26) :
    ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x (M.s ^ r)) q V e < M.s / 2 := by
  classical
  have hs : 1 ≤ M.s := by linarith [M.log]
  have hmem : X.liftBlocks D.grid i x (M.s ^ r) ⊆
      X.liftBlocks D.grid i x (M.s ^ 26) := by
    intro y hy
    simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact hy.trans (pow_le_pow_right₀ hs hr)
  have hsites : X.liftBlockSites D.grid i (X.liftBlocks D.grid i x (M.s ^ r)) ⊆
      X.liftBlockSites D.grid i (X.liftBlocks D.grid i x (M.s ^ 26)) := by
    intro y hy
    simp only [TorusChain.liftBlockSites, Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact hmem hy
  intro e
  have h := (cutoff_bounds M x q V).2 hχ e
  rcases e with e | e | y
  · simp only [TorusChain.liftPatchChords] at h ⊢
    split
    · rename_i he
      simpa [hsites he.1, hsites he.2] using h
    · linarith
  · simp only [TorusChain.liftPatchChords] at h ⊢
    split
    · rename_i he
      simpa [hmem he.1, hmem he.2] using h
    · linarith
  · simp only [TorusChain.liftPatchChords] at h ⊢
    split
    · rename_i he
      simpa [hsites he] using h
    · linarith

omit [NeZero L] in
theorem cutoff_good (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n)
    (hχ : D.pinCutoff X i x x (M.s ^ 26) (M.s / 3) (M.s / 2) q V ≠ 0) :
    X.LiftGood D.grid D.strength D.nextStrength i (X.liftBlocks D.grid i x (M.s ^ 25)) q V :=
  fun e => (cutoff_chord_small M x q V hχ (by decide : 25 ≤ 26) e).le.trans
    (by linarith [M.log])

theorem prediction_support (hL : (L : ℝ) ≤ M.s ^ 6)
    (x : X.Grp i) (Y : X.Grp (i + 1)) (h : prediction M x Y ≠ 0) :
    X.liftParentDist D.grid i x Y ≤ M.s ^ 6 := by
  by_contra! hh
  apply h
  exact LiftGluingProof.truncated_fold_zero X D.grid i M.lawful D.covariance M.s
    (by rwa [M.side_eq]) x Y hh

omit [NeZero L] in
private theorem raw_weight_nonneg (M : Patch D X i) (a : ℝ) (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) :
    1 ≤ X.liftChordWeight D.grid D.strength D.nextStrength a i x q V :=
  (clipped_weight_one M a q V x).trans (min_le_right _ _)

omit [NeZero L] in
private theorem unclip {t a d W : ℝ} (h : Real.exp (-a*t) * d ≤ W) :
    d ≤ Real.exp (a*t) * W := by
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (a*t))
  rw [← mul_assoc, ← Real.exp_add, show a*t + -a*t = 0 by ring, Real.exp_zero, one_mul] at hh
  exact hh

omit [NeZero L] in
theorem parent_raw (a : ℝ) (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) :
    X.liftParentChord D.grid D.strength i q V x ≤
      X.liftChordWeight D.grid D.strength D.nextStrength a i x q V := by
  classical
  have h := Finset.single_le_sum
    (f := fun y => Real.exp (-a * (X.per i).dist x y) *
      X.liftParentChord D.grid D.strength i q V y)
    (fun _ _ => by unfold TorusChain.liftParentChord; positivity) (Finset.mem_univ x)
  have hd : (X.per i).dist x x = 0 := le_antisymm
    (by simpa [euclNorm] using (ObsTorus.dist_le (X.per i) (z := 0)
      (x := x) (y := x) (by simp))) (Tools.dist_nonneg _ _ _)
  rw [hd, mul_zero, Real.exp_zero, one_mul] at h
  unfold TorusChain.liftChordWeight
  have h₁ : 0 ≤ ∑ e : EdgeOf (X.Grp i),
      Real.exp (-a * (X.per i).dist x e.1) * X.liftFineChord D.strength i q e :=
    Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
  have h₂ : 0 ≤ ∑ e : EdgeOf (X.Grp (i + 1)),
      Real.exp (-a * X.liftParentDist D.grid i x e.1) *
        X.liftFineChord D.nextStrength (i + 1) V e :=
    Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
  linarith

omit [NeZero L] in
theorem output_raw (a : ℝ) (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (e : EdgeOf (X.Grp (i + 1))) :
    X.liftFineChord D.nextStrength (i + 1) V e ≤
      Real.exp (a * X.liftParentDist D.grid i x e.1) *
        X.liftChordWeight D.grid D.strength D.nextStrength a i x q V := by
  classical
  apply unclip
  have h := Finset.single_le_sum
    (f := fun e : EdgeOf (X.Grp (i + 1)) => Real.exp (-a *
      X.liftParentDist D.grid i x e.1) * X.liftFineChord D.nextStrength (i + 1) V e)
    (fun _ _ => by unfold TorusChain.liftFineChord; positivity) (Finset.mem_univ e)
  unfold TorusChain.liftChordWeight
  have h₁ : 0 ≤ ∑ e : EdgeOf (X.Grp i),
      Real.exp (-a * (X.per i).dist x e.1) * X.liftFineChord D.strength i q e :=
    Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftFineChord; positivity
  have h₂ : 0 ≤ ∑ y, Real.exp (-a * (X.per i).dist x y) *
      X.liftParentChord D.grid D.strength i q V y :=
    Finset.sum_nonneg fun _ _ => by unfold TorusChain.liftParentChord; positivity
  linarith

/-- A short representative and its coordinate box give a telescoping chord estimate.
The anchor-to-parent chord is treated separately. -/
theorem path_scaled (x : X.Grp i) (Y : X.Grp (i + 1))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hY : Y ∈ LiftOneProof.patch D X i x) (u : ℝ) (hu : 0 ≤ u)
    (hp : X.liftParentChord D.grid D.strength i q V x ≤ u)
    (he : ∀ e : EdgeOf (X.Grp (i + 1)), e.1 ∈ LiftOneProof.patch D X i x →
      M.U.tip e ∈ LiftOneProof.patch D X i x →
      X.liftParentDist D.grid i x e.1 ≤ L * (3 + radius M x Y) →
      X.liftFineChord D.nextStrength (i + 1) V e ≤ u) :
    Real.sqrt D.strength * ‖(q x : Amb n) - V Y‖ ≤ 9 * (1 + radius M x Y) * u := by
  let o := LiftOneProof.anchor D X i x
  let r := radius M x Y
  let f := fun w : Lattice => Real.sqrt D.nextStrength • (V (M.U.proj (o + w)) : Amb n)
  obtain ⟨v, hv, hlen, hmem⟩ := M.patch_walk x Y hY
  have hlen' : euclNorm v ≤ 2 + r :=
    le_of_mul_le_mul_left hlen (by linarith [M.side])
  have hpath := box_chord f v hu (fun w j hw ht => by
    let e : EdgeOf (X.Grp (i + 1)) := (M.U.proj (o + w), j)
    have htip : M.U.tip e = M.U.proj (o + (w + unitStep j)) := by
      simp [e, Periods.tip, Periods.step, map_add, add_assoc]
    have hnorm : euclNorm w ≤ euclNorm v := by
      apply ObsTorus.euclNorm_mono
      intro k
      have := hw k
      rw [abs_le]
      by_cases hk : 0 ≤ v k
      · rw [abs_of_nonneg hk]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    have hd : M.U.dist (parent M x) e.1 ≤ euclNorm w := by
      apply ObsTorus.dist_le M.U
      change M.U.proj w = M.U.proj (o + w) - M.U.proj o
      rw [map_add]; abel
    have hb : X.liftParentDist D.grid i x e.1 ≤ L * (3 + r) := by
      refine (M.parentDist_upper x e.1).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hd.trans (hnorm.trans hlen')]
    calc
      ‖f (w + unitStep j) - f w‖ = X.liftFineChord D.nextStrength (i + 1) V e := by
        dsimp [f]
        rw [← htip, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rfl
      _ ≤ u := he e (hmem _ hw) (htip ▸ hmem _ ht) hb)
  have hh : ‖f v - f 0‖ = Real.sqrt D.nextStrength * ‖(V Y : Amb n) - V (parent M x)‖ := by
    dsimp [f]
    rw [hv, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hh] at hpath
  have hnext : 0 < D.nextStrength := by linarith [M.strength_pos, M.next]
  have hsqrt : Real.sqrt D.strength ≤ 2 * Real.sqrt D.nextStrength := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt M.strength_pos.le, Real.sq_sqrt hnext.le]
    linarith [M.next]
  have hstep := (DriftHighPrediction.stepNorm_le_two_eucl v).trans
    (mul_le_mul_of_nonneg_left hlen' (by norm_num))
  have hr : 0 ≤ r := Tools.dist_nonneg _ _ _
  have hcoarse : Real.sqrt D.strength * ‖(V Y : Amb n) - V (parent M x)‖ ≤
      4 * (2 + r) * u := by
    calc
      _ ≤ (2 * Real.sqrt D.nextStrength) * _ :=
        mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
      _ ≤ 2 * (u * stepNorm v) := by linarith
      _ ≤ 2 * (u * (2 * (2 + r))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ Real.sqrt D.strength * (‖(q x : Amb n) - V (parent M x)‖ +
          ‖(V (parent M x) : Amb n) - V Y‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)
    _ ≤ u + 4 * (2 + r) * u := by
      rw [mul_add, norm_sub_rev (V (parent M x) : Amb n) (V Y)]
      exact add_le_add hp hcoarse
    _ ≤ _ := by nlinarith only [mul_nonneg hr hu]

theorem prediction_in_patch (hL : (L : ℝ) ≤ M.s ^ 6)
    (x : X.Grp i) (Y : X.Grp (i + 1)) (h : prediction M x Y ≠ 0) :
    Y ∈ LiftOneProof.patch D X i x := by
  have hs : 1 ≤ M.s := by linarith [M.log]
  simpa [LiftOneProof.patch, TorusChain.liftBlocks] using
    (prediction_support M hL x Y h).trans (pow_le_pow_right₀ hs (by decide : 6 ≤ 14))

/-- The raw chord weight, before clipping, controls the whole parent-to-site path. -/
theorem raw_chord_bound (hL : (L : ℝ) ≤ M.s ^ 6) (a : ℝ) (ha : 0 ≤ a)
    (x : X.Grp i) (Y : X.Grp (i + 1)) (h : prediction M x Y ≠ 0)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    Real.sqrt D.strength * ‖(q x : Amb n) - V Y‖ ≤ 9 * (1 + radius M x Y) *
      (Real.exp (a * L * (3 + radius M x Y)) *
        X.liftChordWeight D.grid D.strength D.nextStrength a i x q V) := by
  let W := X.liftChordWeight D.grid D.strength D.nextStrength a i x q V
  have hW : 0 ≤ W := zero_le_one.trans (raw_weight_nonneg M a x q V)
  have hr : 0 ≤ radius M x Y := Tools.dist_nonneg _ _ _
  apply path_scaled M x Y q V (prediction_in_patch M hL x Y h) _ (by positivity)
  · exact (parent_raw a x q V).trans (le_mul_of_one_le_left hW
      (Real.one_le_exp (by positivity)))
  · intro e _ _ he
    refine (output_raw a x q V e).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) hW)
    calc
      _ ≤ a * ((L : ℝ) * (3 + radius M x Y)) := mul_le_mul_of_nonneg_left he ha
      _ = _ := by ring

private theorem parent_in_patch (hL : (L : ℝ) ≤ M.s ^ 6) (x : X.Grp i) :
    parent M x ∈ LiftOneProof.patch D X i x := by
  have hd : M.U.dist (parent M x) (parent M x) = 0 := le_antisymm
    (by simpa [euclNorm] using (ObsTorus.dist_le M.U (z := 0)
      (x := parent M x) (y := parent M x) (by simp))) (Tools.dist_nonneg _ _ _)
  have hh := M.parentDist_upper x (parent M x)
  change X.liftParentDist D.grid i x (parent M x) ≤ _ at hh
  rw [hd, add_zero, mul_one] at hh
  have hs : 1 ≤ M.s := by linarith [M.log]
  simpa [LiftOneProof.patch, TorusChain.liftBlocks] using
    hh.trans (hL.trans (pow_le_pow_right₀ hs (by decide : 6 ≤ 14)))

/-- On the pin cutoff the same path has length bounded by the log cutoff
times the coarse distance. -/
theorem cutoff_path_bound (hL : (L : ℝ) ≤ M.s ^ 6)
    (x : X.Grp i) (Y : X.Grp (i + 1)) (h : prediction M x Y ≠ 0)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hχ : D.pinCutoff X i x x (M.s ^ 26) (M.s / 3) (M.s / 2) q V ≠ 0) :
    Real.sqrt D.strength * ‖(q x : Amb n) - V Y‖ ≤ 9 * (1 + radius M x Y) * (M.s / 2) := by
  classical
  have hs := cutoff_chord_small M x q V hχ (by decide : 14 ≤ 26)
  apply path_scaled M x Y q V (prediction_in_patch M hL x Y h) _ (by linarith [M.log])
  · have hm : x ∈ X.liftBlockSites D.grid i (X.liftBlocks D.grid i x (M.s ^ 14)) := by
      simpa [TorusChain.liftBlockSites, LiftOneProof.patch, parent] using parent_in_patch M hL x
    simpa only [TorusChain.liftPatchChords, hm, ite_true] using (hs (.inr (.inr x))).le
  · intro e he ht _
    change e.1 ∈ X.liftBlocks D.grid i x (M.s ^ 14) at he
    change M.U.tip e ∈ X.liftBlocks D.grid i x (M.s ^ 14) at ht
    simpa only [TorusChain.liftPatchChords, he, ht, and_self, ite_true] using
      (hs (.inr (.inl e))).le

end
end SigmaModel.PinVerticalProof
