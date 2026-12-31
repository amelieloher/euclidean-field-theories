module

public import SigmaModel.Proofs.Lift.Gluing.PatchContext

/-! The receiving-site completion as a translated common patch in LiftGluing (L4018–L4020). -/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftGluingProof

open Tools ObsTorus Classical

variable {n L : ℕ} [NeZero L]
variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

namespace PatchContext

variable (H : PatchContext D X i) (Y : X.Grp (i + 1)) (v : Lattice)

/-- Fine site corresponding to a lattice representative relative to the source block. -/
noncomputable abbrev sourceSite := H.T.proj (D.grid.mat *ᵥ H.U.lift Y + v)

/-- Coarse coordinate of the receiving patch centre. -/
noncomputable abbrev receiverIndex := D.grid.index (H.T.lift (H.sourceSite Y v))

/-- The fine coordinate of the receiving site in its auxiliary patch. -/
noncomputable abbrev receiverSite := H.A.proj
  (H.T.lift (H.sourceSite Y v) - D.grid.mat *ᵥ H.receiverIndex Y v)

noncomputable abbrev sourceLabel := H.B.proj (-D.grid.index v)

noncomputable abbrev receiverBlocks := X.liftBlocks D.grid i (H.sourceSite Y v) (H.s ^ 14)

noncomputable abbrev receiverPull (j : (liftAux L D.strength).Grp 1) :=
  H.U.proj (H.receiverIndex Y v + H.B.lift j)

@[expose] noncomputable def receiverOutput (V : Config (X.Grp (i + 1)) n) :
    Config ((liftAux L D.strength).Grp 1) n :=
  fun j => if H.receiverPull Y v j ∈ H.receiverBlocks Y v then V (H.receiverPull Y v j)
    else V (H.U.proj (H.receiverIndex Y v))

@[expose] noncomputable def receiverInput (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    Config ((liftAux L D.strength).Grp 0) n :=
  fun y =>
    let x := H.T.proj (D.grid.mat *ᵥ H.receiverIndex Y v + D.inputLift y)
    if H.T.blockOf D.grid H.U x ∈ H.receiverBlocks Y v then q x
    else H.receiverOutput Y v V (D.chart.parent y)

theorem lift_sourceSite :
    ∃ a : Lattice, H.U.proj a = 0 ∧
      H.T.lift (H.sourceSite Y v) = D.grid.mat *ᵥ (H.U.lift Y + a) + v := by
  have hp : H.T.proj (H.T.lift (H.sourceSite Y v) -
      (D.grid.mat *ᵥ H.U.lift Y + v)) = 0 := by
    rw [map_sub, H.T.proj_lift, sub_self]
  obtain ⟨a, ha, he⟩ := (H.coarse _).mp hp
  refine ⟨a, ha, ?_⟩
  rw [Matrix.mulVec_add, ← he]
  abel

theorem receiver_index :
    ∃ a : Lattice, H.U.proj a = 0 ∧
      H.receiverIndex Y v = D.grid.index v + H.U.lift Y + a := by
  obtain ⟨a, ha, he⟩ := H.lift_sourceSite Y v
  refine ⟨a, ha, ?_⟩
  change D.grid.index (H.T.lift (H.sourceSite Y v)) = _
  rw [he, add_comm (D.grid.mat *ᵥ (H.U.lift Y + a)), H.lawful.index_add]
  abel

theorem receiver_site :
    H.receiverSite Y v = H.A.proj (v - D.grid.mat *ᵥ D.grid.index v) := by
  obtain ⟨a, ha, he⟩ := H.lift_sourceSite Y v
  change H.A.proj (H.T.lift (H.sourceSite Y v) -
    D.grid.mat *ᵥ D.grid.index (H.T.lift (H.sourceSite Y v))) = _
  rw [he, add_comm (D.grid.mat *ᵥ (H.U.lift Y + a)), H.lawful.index_add]
  simp only [Matrix.mulVec_add]
  congr 1
  abel

theorem receiver_pull (j : (liftAux L D.strength).Grp 1) :
    H.receiverPull Y v j = H.U.proj (H.U.lift Y + (D.grid.index v + H.B.lift j)) := by
  obtain ⟨a, ha, he⟩ := H.receiver_index Y v
  change H.U.proj (H.receiverIndex Y v + H.B.lift j) = _
  rw [he]
  simp only [map_add, ha, add_zero]
  abel

theorem receiver_input_proj (y : (liftAux L D.strength).Grp 0) :
    H.T.proj (D.grid.mat *ᵥ H.receiverIndex Y v + D.inputLift y) =
      H.T.proj (D.grid.mat *ᵥ H.U.lift Y +
        (D.grid.mat *ᵥ D.grid.index v + D.inputLift y)) := by
  obtain ⟨a, ha, he⟩ := H.receiver_index Y v
  have hp := (H.coarse _).mpr ⟨a, ha, rfl⟩
  simp only [he, Matrix.mulVec_add, map_add, hp, add_zero]
  abel

theorem receiver_sourceLabel (hv : euclNorm v ≤ H.s ^ 19) :
    H.receiverPull Y v (H.sourceLabel v) = Y := by
  rw [H.receiver_pull]
  have hsmall : 2 * euclNorm (-D.grid.index v) < liftAuxSide D.strength := by
    rw [euclNorm_neg]
    exact H.coarse_rep_small (H.index_small hv)
  have hrep : H.B.lift (H.B.proj (-D.grid.index v)) = -D.grid.index v := by
    apply square_lift_proj
    simpa [B, towerSide] using hsmall
  change H.U.proj (H.U.lift Y + (D.grid.index v +
    H.B.lift (H.B.proj (-D.grid.index v)))) = _
  rw [hrep, add_neg_cancel, add_zero, H.U.proj_lift]

theorem source_parent :
    H.T.blockOf D.grid H.U (H.sourceSite Y v) =
      H.U.proj (H.U.lift Y + D.grid.index v) := by
  unfold sourceSite
  rw [blockOf_proj H.lawful H.coarse, add_comm (D.grid.mat *ᵥ H.U.lift Y),
    H.lawful.index_add, add_comm (D.grid.index v) (H.U.lift Y)]

theorem receiver_subset (hv : D.grid.centreDist v 0 ≤ H.s ^ 18) :
    H.receiverBlocks Y v ⊆ liftGluingBlocks D X i Y := by
  intro Z hZ
  have hv' : euclNorm v ≤ H.s ^ 18 + L := by
    have h := centre_norm_le D.grid H.lawful v
    rw [H.side] at h
    linarith
  have hL : (L : ℝ) ≤ H.s ^ 18 := H.side_le_log.trans
    (by simpa using H.pow_mono 1 18 (by decide))
  have hp : (L : ℝ) * H.U.dist (H.T.blockOf D.grid H.U (H.sourceSite Y v)) Y ≤
      12 * H.s ^ 18 := by
    rw [H.source_parent]
    have hd : H.U.dist (H.U.proj (H.U.lift Y + D.grid.index v)) Y ≤
        euclNorm (D.grid.index v) := by
      rw [dist_symm]
      exact ObsTorus.dist_le H.U (by simp [H.U.proj_lift])
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      ((H.index_bound v).trans (by linarith))
  have hz : X.liftParentDist D.grid i (H.sourceSite Y v) Z ≤ H.s ^ 14 := by
    simpa only [receiverBlocks, TorusChain.liftBlocks, Finset.mem_filter,
      Finset.mem_univ, true_and] using hZ
  have hdist := LiftChordProof.parentDist_lower X H.lawful i H.coarse (H.sourceSite Y v) Z
  rw [H.side] at hdist
  have ht := dist_triangle H.U Z (H.T.blockOf D.grid H.U (H.sourceSite Y v)) Y
  rw [dist_symm H.U Z (H.T.blockOf D.grid H.U (H.sourceSite Y v))] at ht
  have h₁ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (L : ℝ))
  have h₂ : H.s ^ 14 ≤ H.s ^ 18 := H.pow_mono 14 18 (by decide)
  have h₃ : 14 * H.s ^ 18 ≤ H.s ^ 20 :=
    (H.pow_mul_le 14 (by linarith [H.log]) 18).trans (H.pow_mono 19 20 (by decide))
  simp only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  linarith

theorem receiver_pole_mem (hv : D.grid.centreDist v 0 ≤ H.s ^ 18) :
    H.U.proj (H.receiverIndex Y v) ∈ liftGluingBlocks D X i Y := by
  have hnear := place_near_parent H.lawful H.T H.U H.coarse (H.sourceSite Y v)
  have h : H.T.blockOf D.grid H.U (H.sourceSite Y v) ∈ H.receiverBlocks Y v := by
    simp only [receiverBlocks, TorusChain.liftBlocks, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [LiftChordProof.parentDist_eq_place X D.grid i H.coarse]
    exact hnear.trans (by rw [H.side]; exact H.side_le_log.trans (by
      simpa using H.pow_mono 1 14 (by decide)))
  exact H.receiver_subset Y v hv h

theorem coherent_read (V : Config (X.Grp (i + 1)) n)
    (hcoh : D.chart.IsCoherent (V Y)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V))
    (Z : X.Grp (i + 1)) (hZ : Z ∈ liftGluingBlocks D X i Y) :
    0 < inner ℝ (V Y : Amb n) (V Z : Amb n) ∧
      ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (V Y : Amb n) (V Z : Amb n)‖ ≤ H.s ^ 45 := by
  obtain ⟨w, hw, hd⟩ := ObsTorus.exists_shortest H.U Y Z
  have hm : (L : ℝ) * euclNorm w ≤ H.s ^ 20 := by
    rw [hd, dist_symm]
    simpa only [liftGluingBlocks, Finset.mem_filter, Finset.mem_univ, true_and] using hZ
  have he : H.U.proj (H.U.lift Y + w) = Z := by
    rw [map_add, H.U.proj_lift, hw]
    abel
  have hh := hcoh (H.B.proj w)
  rw [H.readOutput Y V w hm, he] at hh
  exact hh

theorem receiver_coherent (V : Config (X.Grp (i + 1)) n)
    (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (hcoh : D.chart.IsCoherent (V Y)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)) :
    D.chart.IsCoherent (V Y) (H.receiverOutput Y v V) := by
  intro j
  unfold receiverOutput
  split_ifs with hj
  · exact H.coherent_read Y V hcoh _ (H.receiver_subset Y v hv hj)
  · exact H.coherent_read Y V hcoh _ (H.receiver_pole_mem Y v hv)

theorem receiver_kernel (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (τ η : Bg.RotPlane n)
    (hχ : X.liftCutoff D.grid D.strength D.nextStrength i (H.sourceSite Y v) q V ≠ 0) :
    D.kernel X i q V (H.sourceSite Y v, τ) (Y, η) =
      liftPlaneKernel (foldKernel H.T.lift H.U.proj
        (liftTruncatedPred D.grid D.covariance H.s)) (H.sourceSite Y v, τ) (Y, η) +
      X.liftCutoff D.grid D.strength D.nextStrength i (H.sourceSite Y v) q V *
      ∑ j, if H.receiverPull Y v j = Y then
        D.uncutCorrection (H.receiverInput Y v q V) (H.receiverOutput Y v V)
          (H.receiverSite Y v, τ) (j, η) else 0 := by
  unfold LiftStepData.kernel
  dsimp only [Matrix.add_apply, Matrix.of_apply]
  rw [ite_eq_right hχ]
  rfl

end PatchContext

end SigmaModel.LiftGluingProof
