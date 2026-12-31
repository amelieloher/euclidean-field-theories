module

public import SigmaModel.Proofs.Lift.Gluing.RowGlue
public import SigmaModel.Proofs.Lift.Gluing.ActionGeometry

/-! The sum of matching divergence terms on the common patch, LiftGluing L4058. -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof.PatchContext

open LiftGluingTools Tools ObsTorus Classical

variable {n L : ℕ} [NeZero L]
variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (H : PatchContext D X i) (Y : X.Grp (i + 1))


noncomputable def rowRepresentatives : Finset Lattice :=
  (spinWindow 0 ⌈2 * H.s ^ 18⌉₊).filter fun v => D.grid.centreDist v 0 ≤ H.s ^ 18

theorem mem_rowRepresentatives {v : Lattice} :
    v ∈ H.rowRepresentatives ↔ D.grid.centreDist v 0 ≤ H.s ^ 18 := by
  unfold rowRepresentatives
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hv := H.near_norm (by decide : 1 ≤ 18) h
  unfold spinWindow
  apply Fintype.mem_piFinset.mpr
  intro j
  apply Finset.mem_Icc.mpr
  simp only [Pi.zero_apply, zero_sub, zero_add]
  have hc := (coord_abs_le v j).trans (hv.trans (Nat.le_ceil _))
  exact_mod_cast abs_le.mp hc

private noncomputable def labels := H.rowRepresentatives ×ˢ (Finset.univ : Finset (Bg.RotPlane n))

private noncomputable abbrev realLabel (a : LiftLabel Lattice n) : LiftLabel (X.Grp i) n :=
  (H.sourceSite Y a.1, a.2)

private noncomputable abbrev auxLabel (a : LiftLabel Lattice n) :
    LiftLabel ((liftAux L D.strength).Grp 0) n :=
  (H.A.proj a.1, a.2)

private theorem real_inj : Set.InjOn (H.realLabel Y) (H.labels : Set (LiftLabel Lattice n)) := by
  intro a ha b hb he
  have ha' : a.1 ∈ H.rowRepresentatives := (Finset.mem_product.mp ha).1
  have hb' : b.1 ∈ H.rowRepresentatives := (Finset.mem_product.mp hb).1
  have hr (w : Lattice) (hw : w ∈ H.rowRepresentatives) : euclNorm w ≤ H.s ^ 19 :=
    H.norm_to_small ((H.near_norm (by decide : 1 ≤ 18) (H.mem_rowRepresentatives.mp hw)).trans
      (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18]))
  refine Prod.ext (H.short_injective (hr _ ha') (hr _ hb') ?_)
    (congrArg (fun x : LiftLabel (X.Grp i) n => x.2) he)
  apply add_left_cancel (a := H.T.proj (D.grid.mat *ᵥ H.U.lift Y))
  simpa only [realLabel, sourceSite, map_add] using congrArg Prod.fst he

private theorem aux_inj : Set.InjOn H.auxLabel (H.labels : Set (LiftLabel Lattice n)) := by
  intro a ha b hb he
  have ha' : a.1 ∈ H.rowRepresentatives := (Finset.mem_product.mp ha).1
  have hb' : b.1 ∈ H.rowRepresentatives := (Finset.mem_product.mp hb).1
  have hr (w : Lattice) (hw : w ∈ H.rowRepresentatives) : euclNorm w ≤ H.s ^ 19 :=
    H.norm_to_small ((H.near_norm (by decide : 1 ≤ 18) (H.mem_rowRepresentatives.mp hw)).trans
      (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18]))
  exact Prod.ext (H.short_injective_aux (hr _ ha') (hr _ hb') (congrArg Prod.fst he))
    (congrArg (fun x : LiftLabel ((liftAux L D.strength).Grp 0) n => x.2) he)

private theorem real_outside (x : LiftLabel (X.Grp i) n)
    (hx : x ∉ H.labels.image (H.realLabel Y)) :
    H.s ^ 18 < X.liftParentDist D.grid i x.1 Y := by
  by_contra! h
  obtain ⟨v, hv, hd⟩ := parentDist_witness X D.grid i H.coarse x.1 Y (H.U.lift Y) (H.U.proj_lift Y)
  apply hx
  apply Finset.mem_image.mpr
  refine ⟨(v, x.2), Finset.mem_product.mpr ⟨H.mem_rowRepresentatives.mpr (hd.trans_le h),
    Finset.mem_univ _⟩, Prod.ext hv rfl⟩

private theorem aux_outside (x : LiftLabel ((liftAux L D.strength).Grp 0) n)
    (hx : x ∉ H.labels.image H.auxLabel) :
    H.s ^ 18 < (liftAux L D.strength).liftParentDist D.grid 0 x.1 0 := by
  by_contra! h
  obtain ⟨v, hv, hd⟩ := parentDist_witness (liftAux L D.strength) D.grid 0
    H.auxCoarse x.1 0 0 (map_zero _)
  rw [Matrix.mulVec_zero, zero_add] at hv
  apply hx
  apply Finset.mem_image.mpr
  refine ⟨(v, x.2), Finset.mem_product.mpr ⟨H.mem_rowRepresentatives.mpr (hd.trans_le h),
    Finset.mem_univ _⟩, Prod.ext hv rfl⟩

/-- The joint divergence of a single column is identical on the two periods on the good patch. -/
theorem joint_eq {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form) (hn : 0 < n)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hRange : UncutRangeAtStep H)
    (hOne : ∀ x α, H.s ^ 18 < X.liftParentDist D.grid i x.1 α.1 →
      ∀ q V, D.kernel X i q V x α = 0)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hb : Real.exp 1 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (hgood : X.LiftGood D.grid D.strength D.nextStrength i
      (liftGluingBlocks D X i Y) q V)
    (hcoh : D.chart.IsCoherent (V Y)
      (liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V)) (η : Bg.RotPlane n) :
    let q₁ := liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
    let V₁ := liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V
    liftJointDiv (jointAction D X i) (D.kernel X i) (Pi.single (Y, η) 1) q V =
      liftJointDiv (jointAction D (liftAux L D.strength) 0) D.uncut (Pi.single (0, η) 1) q₁ V₁ := by
  classical
  intro q₁ V₁
  have hreal (x : LiftLabel (X.Grp i) n) (hx : x ∉ H.labels.image (H.realLabel Y))
      (q' : Config (X.Grp i) n) :
      D.kernel X i q' V x (Y, η) = 0 :=
    hOne x (Y, η) (H.real_outside Y x hx) q' V
  have haux (x : LiftLabel ((liftAux L D.strength).Grp 0) n) (hx : x ∉ H.labels.image H.auxLabel)
      (q' : Config ((liftAux L D.strength).Grp 0) n) :
      D.uncut q' V₁ x (0, η) = 0 := by
    have hfar := H.aux_outside x hx
    have hc := (hRange (0, η) x).1 ((H.pow_mono 11 18 (by decide)).trans_lt hfar) q' V₁
    have hp := truncated_fold_zero (liftAux L D.strength) D.grid 0 H.lawful D.covariance H.s
      (by rw [H.side]; exact H.side_le_log.trans (by simpa using H.pow_mono 1 6 (by decide)))
      x.1 0 ((H.pow_mono 6 18 (by decide)).trans_lt hfar)
    unfold LiftStepData.uncut LiftStepData.chartPrediction
    simp [Matrix.add_apply, hc, liftPlaneKernel, hp]
  have hauxSum :
      liftJointDiv (jointAction D (liftAux L D.strength) 0) D.uncut
        (Pi.single (0, η) 1) q₁ V₁ =
      (∑ x ∈ H.labels.image H.auxLabel,
        (D.uncut q₁ V₁ x (0, η) *
          liftBasisDeriv x (fun u => jointAction D (liftAux L D.strength) 0 u V₁) q₁ -
          liftBasisDeriv x (fun u => D.uncut u V₁ x (0, η)) q₁)) +
        liftBasisDeriv (0, η) (jointAction D (liftAux L D.strength) 0 q₁) V₁ := by
    convert jointDiv_restrict (jointAction D (liftAux L D.strength) 0) D.uncut
      q₁ V₁ (0, η) (H.labels.image H.auxLabel) haux using 1
    congr 2
    apply Subsingleton.elim
  rw [jointDiv_restrict _ _ _ _ _ _ hreal, hauxSum]
  rw [Finset.sum_image (H.real_inj Y), Finset.sum_image H.aux_inj,
    H.joint_output_match Y hg hn q V η]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hv := H.mem_rowRepresentatives.mp (Finset.mem_product.mp ha).1
  rw [show H.realLabel Y a = (H.sourceSite Y a.1, a.2) by rfl,
    show H.auxLabel a = (H.A.proj a.1, a.2) by rfl]
  rw [row_value_eq H Y a.1 hg hf hcov hRange hv q V hb hb' hgood hcoh a.2 η,
    row_deriv_eq H Y a.1 hg hf hcov hRange hv q V hb hb' hgood hcoh a.2 η,
    H.joint_input_match Y a.1 hf hg hn hv q V a.2]

end SigmaModel.LiftGluingProof.PatchContext


