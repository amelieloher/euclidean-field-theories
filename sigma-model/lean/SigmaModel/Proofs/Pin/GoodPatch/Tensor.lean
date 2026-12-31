module

public import SigmaModel.Proofs.Pin.GoodPatch.Context

/-! Tensor coefficient gluing in PinGoodPatchResidual, L4517–L4526 and L4551. -/

public section

open scoped Matrix
namespace SigmaModel.PinGoodPatch.GoodPatch

open LiftGluingProof Tools ObsTorus Classical

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (P : GoodPatch D X i)

abbrev AuxFine (D : LiftStepData n L) := (liftAux L D.strength).Grp 0
abbrev AuxCoarse (D : LiftStepData n L) := (liftAux L D.strength).Grp 1

/-- The local consequences of PinUncutLocal on the fixed step. -/
abbrev TensorLocal (order : ℕ) :=
  ∀ (S : PinSource (AuxCoarse D) n) (x y : LiftLabel (AuxFine D) n),
    (Real.log D.strength ^ 13 < D.pinDiameter S x.1 y.1 →
      ∀ e q V, LiftCoherentPair D e q V → D.pinUncutTensor order q V S x y = 0) ∧
    ∀ (Z : AuxCoarse D) (e e' : Sph n) (q q' : Config (AuxFine D) n)
      (V V' : Config (AuxCoarse D) n),
      LiftCoherentPair D e q V → LiftCoherentPair D e' q' V' →
      let a := ((liftAux L D.strength).per 0).proj
        (D.grid.mat *ᵥ ((liftAux L D.strength).per 1).lift Z)
      (∀ u, ((liftAux L D.strength).per 0).dist x.1 u ≤ Real.log D.strength ^ 13 →
        q' (u + a) = q u) →
      (∀ Y, (liftAux L D.strength).liftParentDist D.grid 0 x.1 Y ≤
        Real.log D.strength ^ 13 → V' (Y + Z) = V Y) →
      D.pinUncutTensor order q' V' (pinSourceShift Z S) (x.1 + a, x.2) (y.1 + a, y.2) =
        D.pinUncutTensor order q V S x y

theorem short_displacement (v r : Lattice) (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (hd : P.H.T.dist (P.realSite v) (P.realSite r) ≤ P.H.s ^ 13) :
    (∑ z ∈ spinWindow 0 ⌈P.H.s ^ 13⌉₊,
      if P.H.T.proj z = P.realSite r - P.realSite v ∧ euclNorm z ≤ P.H.s ^ 13
        then z else 0) = r - v := by
  classical
  have hv' : euclNorm v ≤ P.H.s ^ 19 := hv.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18)
  have hr' : euclNorm r ≤ P.H.s ^ 19 := hr.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18)
  have hnorm : euclNorm (r - v) ≤ P.H.s ^ 13 := by
    have h := euclNorm_add_le r (-v)
    rw [← sub_eq_add_neg, euclNorm_neg] at h
    have hs : 2 * euclNorm (r-v) < P.H.s ^ 30 := by
      have hh : 2 * euclNorm (r-v) ≤ 4 * P.H.s ^ 19 := by linarith
      exact hh.trans_lt ((mul_lt_mul_of_pos_right (by linarith [P.H.log] : (4 : ℝ) < P.H.s)
        (pow_pos (by linarith [P.H.log]) _)).trans_le
        (by rw [← pow_succ']; exact P.H.pow_mono 20 30 (by decide)))
    rw [dist_eq_of_short P.H.T P.H.long (r-v) (by simp [realSite, PatchContext.sourceSite]) hs]
      at hd
    exact hd
  have hproj : P.H.T.proj (r-v) = P.realSite r - P.realSite v := by
    simp [realSite, PatchContext.sourceSite]
  have hmem : r-v ∈ spinWindow 0 ⌈P.H.s ^ 13⌉₊ := by
    unfold spinWindow
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    simp only [Pi.zero_apply, zero_sub, zero_add]
    have hc := (coord_abs_le (r-v) j).trans (hnorm.trans (Nat.le_ceil _))
    exact_mod_cast abs_le.mp hc
  rw [Finset.sum_eq_single (r-v)]
  · rw [ite_eq_left ⟨hproj, hnorm⟩]
  · intro z _ hz
    split_ifs with he
    · exfalso
      apply hz
      exact P.H.short_injective (he.2.trans (P.H.pow_mono 13 19 (by decide)))
        (hnorm.trans (P.H.pow_mono 13 19 (by decide))) (he.1.trans hproj.symm)
    · rfl
  · exact fun h => (h hmem).elim

noncomputable abbrev tensorPatch (v r : Lattice) :=
  X.liftBlocks D.grid i (P.realSite v) (P.H.s ^ 20) ∪
    X.liftBlocks D.grid i (P.realSite r) (P.H.s ^ 20)

theorem tensor_patch_coherent {v r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s) :
    LiftCoherentPair D (V P.Y) (recvQ P.H P.Y v (P.tensorPatch v r) q V)
      (recvW P.H P.Y v (P.tensorPatch v r) V) := by
  apply P.patch_coherent hv _ _ q V hg
  intro Z hZ
  rcases Finset.mem_union.mp hZ with h | h
  · exact local_rootDist P.H P.x _ (P.near_row hv) Z h
  · exact local_rootDist P.H P.x _ (P.near_row hr) Z h

theorem tensor_patch_contains (v r : Lattice) :
    X.liftBlocks D.grid i (P.realSite v) (P.H.s ^ 14) ⊆ P.tensorPatch v r := by
  intro Z hZ
  apply Finset.mem_union.mpr
  left
  simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
  exact hZ.trans (P.H.pow_mono 14 20 (by decide))

/-- Compare the uncut tensor on the two-site completion to the central completion. -/
theorem tensor_entry_glue (order : ℕ) (hLocal : TensorLocal (D := D) order)
    {v r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s)
    (S : PinSource (AuxCoarse D) n) (τ η : Bg.RotPlane n) :
    D.pinUncutTensor order (recvQ P.H P.Y v (P.tensorPatch v r) q V)
      (recvW P.H P.Y v (P.tensorPatch v r) V) S (P.H.receiverSite P.Y v, τ)
      (P.H.receiverSite P.Y v + P.H.A.proj (r-v), η) =
    D.pinUncutTensor order (P.Q q V) (P.W V)
      (pinSourceShift (P.H.B.proj (D.grid.index v)) S) (P.H.A.proj v, τ)
      (P.H.A.proj r, η) := by
  let H := P.H
  let Z := H.B.proj (D.grid.index v)
  have hrep : H.B.lift Z = D.grid.index v := by
    apply square_lift_proj
    have hh := P.index_small_row hv
    have hh' : (L : ℝ) * euclNorm (D.grid.index v) ≤ 64 * H.s ^ 18 := by
      exact hh.trans (by gcongr; norm_num)
    simpa [PatchContext.B, towerSide] using H.coarse_rep_small (P.coarse_small_row hh')
  have he := (hLocal S (H.receiverSite P.Y v, τ)
    (H.receiverSite P.Y v + H.A.proj (r-v), η)).2 Z (V P.Y) (V P.Y)
      _ (P.Q q V) _ (P.W V)
      (P.tensor_patch_coherent hv hr q V hg) (P.common_coherent q V hg)
  dsimp only at he
  change (∀ u, H.A.dist (H.receiverSite P.Y v) u ≤ H.s ^ 13 →
      P.Q q V (u + H.A.proj (D.grid.mat *ᵥ H.B.lift Z)) =
        recvQ H P.Y v (P.tensorPatch v r) q V u) → _ at he
  have hq := fun u hu => (receiver_input_agrees H P.Y v hv (P.tensorPatch v r)
    (P.tensor_patch_contains v r) q V u hu).symm
  have hV := fun u hu => (receiver_output_agrees H P.Y v hv (P.tensorPatch v r)
    (P.tensor_patch_contains v r) V u hu).symm
  have h := he (by simpa only [hrep] using hq) hV
  rw [hrep, H.receiver_translate_site] at h
  have he' : H.receiverSite P.Y v + H.A.proj (r-v) +
      H.A.proj (D.grid.mat *ᵥ D.grid.index v) = H.A.proj r := by
    rw [add_right_comm, H.receiver_translate_site, ← map_add]
    congr 1
    abel
  rw [he'] at h
  exact h.symm

noncomputable abbrev realOut (a : LiftLabel Lattice n) : LiftLabel (X.Grp (i + 1)) n :=
  (P.realCoarse a.1, a.2)

noncomputable abbrev auxOut (a : LiftLabel Lattice n) : LiftLabel (AuxCoarse D) n :=
  (P.H.B.proj a.1, a.2)

noncomputable abbrev realSource : PinSource Lattice n → PinSource (X.Grp (i + 1)) n :=
  Sum.map P.realOut (Prod.map P.realOut P.realOut)

noncomputable abbrev auxSource : PinSource Lattice n → PinSource (AuxCoarse D) n :=
  Sum.map P.auxOut (Prod.map P.auxOut P.auxOut)

abbrev SourceSmall (S : PinSource Lattice n) : Prop :=
  match S with
  | .inl a => (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18
  | .inr (a,b) => (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18 ∧
      (L : ℝ) * euclNorm b.1 ≤ 32 * P.H.s ^ 18

/-- Folding an active source label has only one representative in the uncut range. -/
theorem tensor_label_unique {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (a : LiftLabel Lattice n) (ha : (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18)
    (j : LiftLabel (AuxCoarse D) n)
    (hp : (P.H.receiverPull P.Y v j.1, j.2) = P.realOut a)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (P.H.receiverSite P.Y v) j.1 ≤
      P.H.s ^ 13) : j = (P.receiverLabel v a.1, a.2) :=
  Prod.ext (P.receiver_label_unique hv ha j.1 (congrArg Prod.fst hp) hj)
    (congrArg (fun a : LiftLabel (X.Grp (i + 1)) n => a.2) hp)

/-- The local tensor on the weak good neighbourhood is the common uncut tensor multiplied
by the two-site cutoff. -/
theorem tensor_glue (order : ℕ) (hLocal : TensorLocal (D := D) order)
    {v r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s)
    (S : PinSource Lattice n) (hS : P.SourceSmall S) (τ η : Bg.RotPlane n) :
    D.pinLocalTensor order X i q V (P.realSource S) (P.realSite v, τ) (P.realSite r, η) =
      D.pinCutoff X i (P.realSite v) (P.realSite r) (P.H.s ^ 20) P.H.s (2 * P.H.s) q V *
      D.pinUncutTensor order (P.Q q V) (P.W V) (P.auxSource S)
        (P.H.A.proj v, τ) (P.H.A.proj r, η) := by
  classical
  let H := P.H
  let χ := D.pinCutoff X i (P.realSite v) (P.realSite r) (H.s ^ 20) H.s (2 * H.s) q V
  by_cases hd : H.T.dist (P.realSite v) (P.realSite r) ≤ H.s ^ 13
  swap
  · have hf := lt_of_not_ge hd
    have hv' : euclNorm v ≤ H.s ^ 19 := hv.trans (H.pow_mul_le 4 (by linarith [H.log]) 18)
    have hr' : euclNorm r ≤ H.s ^ 19 := hr.trans (H.pow_mul_le 4 (by linarith [H.log]) 18)
    rw [fine_dist H P.Y v r hv' hr'] at hf
    have hfar : H.s ^ 13 < D.pinDiameter (P.auxSource S) (H.A.proj v) (H.A.proj r) := by
      cases h : P.auxSource S with
      | inl a => exact hf.trans_le (le_max_left _ _)
      | inr ab => exact hf.trans_le ((le_max_left _ _).trans (le_max_left _ _))
    rw [(hLocal (P.auxSource S) (H.A.proj v, τ) (H.A.proj r, η)).1 hfar
      (V P.Y) _ _ (P.common_coherent q V hg), mul_zero]
    unfold LiftStepData.pinLocalTensor
    dsimp only [Matrix.of_apply]
    rw [ite_eq_left (Or.inl (lt_of_not_ge hd))]
  by_cases hc : χ = 0
  · rw [show D.pinCutoff X i (P.realSite v) (P.realSite r) (H.s ^ 20) H.s
      (2 * H.s) q V = 0 from hc, zero_mul]
    unfold LiftStepData.pinLocalTensor
    dsimp only [Matrix.of_apply]
    rw [ite_eq_left (Or.inr hc)]
  · let K (S' : PinSource (AuxCoarse D) n) :=
      D.pinUncutTensor order (recvQ H P.Y v (P.tensorPatch v r) q V)
        (recvW H P.Y v (P.tensorPatch v r) V) S' (H.receiverSite P.Y v, τ)
        (H.receiverSite P.Y v + H.A.proj (r-v), η)
    let out (a : LiftLabel (AuxCoarse D) n) := (H.receiverPull P.Y v a.1, a.2)
    have he : D.pinLocalTensor order X i q V (P.realSource S)
        (P.realSite v, τ) (P.realSite r, η) = χ * (match P.realSource S with
        | .inl a => ∑ j, if out j = a then K (.inl j) else 0
        | .inr (a,b) => ∑ j, ∑ k, if out j = a ∧ out k = b then K (.inr (j,k)) else 0) := by
      unfold LiftStepData.pinLocalTensor
      dsimp only [Matrix.of_apply]
      rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hd, hc⟩)]
      rw [P.short_displacement v r hv hr hd]
      have hmap : H.A.proj (H.T.lift (P.realSite v) -
          D.grid.mat *ᵥ H.receiverIndex P.Y v + (r-v)) =
          H.receiverSite P.Y v + H.A.proj (r-v) :=
        map_add _ _ _
      rw [hmap]
      rfl
    rw [he]
    congr 1
    have hcoh := P.tensor_patch_coherent hv hr q V hg
    have hzero₁ (j : LiftLabel (AuxCoarse D) n)
        (hf : H.s ^ 13 < (liftAux L D.strength).liftParentDist D.grid 0
          (H.receiverSite P.Y v) j.1) : K (.inl j) = 0 :=
      (hLocal _ _ _).1 (hf.trans_le ((le_max_left _ _).trans (le_max_right _ _)))
        (V P.Y) _ _ hcoh
    have hzero₂ (j k : LiftLabel (AuxCoarse D) n)
        (hf : H.s ^ 13 < (liftAux L D.strength).liftParentDist D.grid 0
          (H.receiverSite P.Y v) j.1) : K (.inr (j,k)) = 0 :=
      (hLocal _ _ _).1 (hf.trans_le (((le_max_left _ _).trans
        (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_left _ _))))
        (V P.Y) _ _ hcoh
    have hzero₃ (j k : LiftLabel (AuxCoarse D) n)
        (hf : H.s ^ 13 < (liftAux L D.strength).liftParentDist D.grid 0
          (H.receiverSite P.Y v) k.1) : K (.inr (j,k)) = 0 :=
      (hLocal _ _ _).1 (hf.trans_le (((le_max_left _ _).trans
        (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_left _ _))))
        (V P.Y) _ _ hcoh
    rcases S with a | ⟨a,b⟩
    · change (∑ j, if out j = P.realOut a then K (.inl j) else 0) =
        D.pinUncutTensor order (P.Q q V) (P.W V) (.inl (P.auxOut a)) _ _
      let j₀ := (P.receiverLabel v a.1, a.2)
      have hout : out j₀ = P.realOut a := Prod.ext (P.receiver_label_pull hv hS) rfl
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left hout]
        unfold K
        rw [P.tensor_entry_glue order hLocal hv hr q V hg]
        simp only [pinSourceShift, j₀, P.receiver_label_shift]
      · intro j _ hj
        split_ifs with hh
        · apply hzero₁
          by_contra! hnear
          exact hj (P.tensor_label_unique hv a hS j hh hnear)
        · rfl
      · simp
    · obtain ⟨ha,hb⟩ := hS
      let j₀ := (P.receiverLabel v a.1, a.2)
      let k₀ := (P.receiverLabel v b.1, b.2)
      have hj₀ : out j₀ = P.realOut a := Prod.ext (P.receiver_label_pull hv ha) rfl
      have hk₀ : out k₀ = P.realOut b := Prod.ext (P.receiver_label_pull hv hb) rfl
      change (∑ j, ∑ k, if out j = P.realOut a ∧ out k = P.realOut b then
        K (.inr (j,k)) else 0) = _
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left ⟨hj₀, hk₀⟩]
          unfold K
          rw [P.tensor_entry_glue order hLocal hv hr q V hg]
          simp only [pinSourceShift, j₀, k₀, P.receiver_label_shift]
          rfl
        · intro k _ hk
          split_ifs with hh
          · apply hzero₃
            by_contra! hnear
            exact hk (P.tensor_label_unique hv b hb k hh.2 hnear)
          · rfl
        · simp
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro k _
        split_ifs with hh
        · apply hzero₂
          by_contra! hnear
          exact hj (P.tensor_label_unique hv a ha j hh.1 hnear)
        · rfl
      · simp

/-- The original output label covered by an active auxiliary source admits a short lift. -/
theorem active_source_rep {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (j : LiftLabel (AuxCoarse D) n)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (P.H.receiverSite P.Y v) j.1 ≤
      P.H.s ^ 13) :
    ∃ a : LiftLabel Lattice n, (L : ℝ) * euclNorm a.1 ≤ 32 * P.H.s ^ 18 ∧
      P.realOut a = (P.H.receiverPull P.Y v j.1, j.2) := by
  let w := D.grid.index v + P.H.B.lift j.1
  refine ⟨(w, j.2), ?_, Prod.ext (P.H.receiver_pull P.Y v j.1).symm rfl⟩
  have h := mul_le_mul_of_nonneg_left (euclNorm_add_le (D.grid.index v) (P.H.B.lift j.1))
    (by positivity : (0 : ℝ) ≤ L)
  rw [mul_add] at h
  dsimp only [w]
  linarith [P.index_small_row hv, receiver_coarse_short P.H P.Y v j.1 hj,
    P.H.pow_mono 13 18 (by decide), pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 18]

/-- The tensor for an output source without a short lift vanishes on the weak good patch. -/
theorem tensor_far (order : ℕ) (hLocal : TensorLocal (D := D) order)
    {v r : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18) (hr : euclNorm r ≤ 4 * P.H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
      (goodBlocks P.H P.x) q V e ≤ 2 * P.H.s)
    (S : PinSource (X.Grp (i + 1)) n)
    (hS : ¬ ∃ S' : PinSource Lattice n, P.SourceSmall S' ∧ P.realSource S' = S)
    (τ η : Bg.RotPlane n) :
    D.pinLocalTensor order X i q V S (P.realSite v, τ) (P.realSite r, η) = 0 := by
  classical
  let H := P.H
  let χ := D.pinCutoff X i (P.realSite v) (P.realSite r) (H.s ^ 20) H.s (2 * H.s) q V
  by_cases hd : H.T.dist (P.realSite v) (P.realSite r) ≤ H.s ^ 13
  swap
  · unfold LiftStepData.pinLocalTensor
    dsimp only [Matrix.of_apply]
    rw [ite_eq_left (Or.inl (lt_of_not_ge hd))]
  by_cases hc : χ = 0
  · unfold LiftStepData.pinLocalTensor
    dsimp only [Matrix.of_apply]
    rw [ite_eq_left (Or.inr hc)]
  · let K (S' : PinSource (AuxCoarse D) n) :=
      D.pinUncutTensor order (recvQ H P.Y v (P.tensorPatch v r) q V)
        (recvW H P.Y v (P.tensorPatch v r) V) S' (H.receiverSite P.Y v, τ)
        (H.receiverSite P.Y v + H.A.proj (r-v), η)
    let out (a : LiftLabel (AuxCoarse D) n) := (H.receiverPull P.Y v a.1, a.2)
    have he : D.pinLocalTensor order X i q V S
        (P.realSite v, τ) (P.realSite r, η) = χ * (match S with
        | .inl a => ∑ j, if out j = a then K (.inl j) else 0
        | .inr (a,b) => ∑ j, ∑ k, if out j = a ∧ out k = b then K (.inr (j,k)) else 0) := by
      unfold LiftStepData.pinLocalTensor
      dsimp only [Matrix.of_apply]
      rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hd, hc⟩)]
      rw [P.short_displacement v r hv hr hd]
      have hmap : H.A.proj (H.T.lift (P.realSite v) -
          D.grid.mat *ᵥ H.receiverIndex P.Y v + (r-v)) =
          H.receiverSite P.Y v + H.A.proj (r-v) := map_add _ _ _
      rw [hmap]
      cases S <;> rfl
    rw [he]
    have hc' := P.tensor_patch_coherent hv hr q V hg
    have hzero (S' : PinSource (AuxCoarse D) n)
        (hf : H.s ^ 13 < D.pinDiameter S' (H.receiverSite P.Y v)
          (H.receiverSite P.Y v + H.A.proj (r-v))) : K S' = 0 :=
      (hLocal S' (H.receiverSite P.Y v, τ)
        (H.receiverSite P.Y v + H.A.proj (r-v), η)).1 hf (V P.Y) _ _ hc'
    rcases S with a | ⟨a,b⟩
    · apply mul_eq_zero.mpr
      right
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj
      · apply hzero
        by_contra! hn
        have hj' : (liftAux L D.strength).liftParentDist D.grid 0
            (H.receiverSite P.Y v) j.1 ≤ H.s ^ 13 :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        obtain ⟨a', ha', hrep⟩ := P.active_source_rep hv j hj'
        exact hS ⟨.inl a', ha', congrArg Sum.inl (hrep.trans hj)⟩
      · rfl
    · apply mul_eq_zero.mpr
      right
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with hj
      · apply hzero
        by_contra! hn
        have hj' : (liftAux L D.strength).liftParentDist D.grid 0
            (H.receiverSite P.Y v) j.1 ≤ H.s ^ 13 :=
          (((le_max_left _ _).trans (le_max_left _ _)).trans
            ((le_max_right _ _).trans (le_max_left _ _))).trans hn
        have hk' : (liftAux L D.strength).liftParentDist D.grid 0
            (H.receiverSite P.Y v) k.1 ≤ H.s ^ 13 :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans
            ((le_max_right _ _).trans (le_max_left _ _))).trans hn
        obtain ⟨a', ha', hrep⟩ := P.active_source_rep hv j hj'
        obtain ⟨b', hb', hrep'⟩ := P.active_source_rep hv k hk'
        exact hS ⟨.inr (a',b'), ⟨ha',hb'⟩,
          congrArg Sum.inr (Prod.ext (hrep.trans hj.1) (hrep'.trans hj.2))⟩
      · rfl

end SigmaModel.PinGoodPatch.GoodPatch
