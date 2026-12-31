module

public import SigmaModel.Proofs.Lift.Gluing.Receiver
public import SigmaModel.Proofs.Lift.Gluing.ActionCompare

/-! The action read sets on corresponding source-centred representatives, L4058. -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open Tools ObsTorus Classical

variable {n L : ℕ} [NeZero L]
variable {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

theorem siteOf_rep {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {g : StepGrid} (T : Periods G) (U : Periods H) (hc : T.IsCoarse g U) (z k : Lattice) :
    T.siteOf g U (U.proj z) k = T.proj (g.mat *ᵥ z + k) := by
  have hp : U.proj (U.lift (U.proj z) - z) = 0 := by rw [map_sub, U.proj_lift, sub_self]
  have hh := (hc _).mpr ⟨U.lift (U.proj z) - z, hp, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hh
  unfold Periods.siteOf
  simp only [map_add, hh]

namespace PatchContext

variable (H : PatchContext D X i) (Y : X.Grp (i + 1)) (v : Lattice)


noncomputable abbrev sourceParent := H.U.proj (H.U.lift Y + D.grid.index v)
noncomputable abbrev commonParent := H.B.proj (D.grid.index v)

theorem corresponding_block (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    let q₁ := liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
    let V₁ := liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V
    V (H.sourceParent Y v) = V₁ (H.commonParent v) ∧
    ∀ m ∈ D.grid.block,
      q (H.T.siteOf D.grid H.U (H.sourceParent Y v) m) =
        q₁ (H.A.siteOf D.grid H.B (H.commonParent v) m) := by
  intro q₁ V₁
  have hidx : (L : ℝ) * euclNorm (D.grid.index v) ≤ H.s ^ 20 :=
    (H.near_index (by decide : 1 ≤ 18) hv).trans
      ((H.pow_mul_le 2 (by linarith [H.log]) 18).trans (H.pow_mono 19 20 (by decide)))
  refine ⟨(H.readOutput Y V _ hidx).symm, ?_⟩
  intro m hm
  let w := D.grid.mat *ᵥ D.grid.index v + m
  have hm' : euclNorm m ≤ 2 * (L : ℝ) := by
    have hi := (ObsFold.mem_block H.lawful m).mp hm
    have hc := (IndexSpread.proof D.grid H.lawful m m).2.1
    rw [hi] at hc
    have hh := centre_norm_le D.grid H.lawful m
    rw [H.side] at hc hh
    linarith
  have hw : euclNorm w ≤ H.s ^ 19 := by
    apply H.norm_to_small
    have hh := euclNorm_add_le (D.grid.mat *ᵥ D.grid.index v) m
    rw [norm_mat H.lawful, H.side] at hh
    have hL := H.side_le_log.trans (by simpa using H.pow_mono 1 18 (by decide))
    exact hh.trans (by linarith [H.near_index (by decide : 1 ≤ 18) hv])
  rw [sourceParent, commonParent, siteOf_rep H.T H.U H.coarse,
    siteOf_rep H.A H.B H.auxCoarse]
  rw [Matrix.mulVec_add, add_assoc]
  exact (H.readInput Y q V w hw).symm

theorem action_patch_radius (m : spinActionPatch (1 + Real.log D.strength) 0) :
    euclNorm m.val ≤ 4 * (1 + H.s) ^ 6 := by
  have hm := m.property
  unfold spinActionPatch spinWindow at hm
  have hc (j : Fin 2) : |(m.val j : ℝ)| ≤ (⌈(1 + H.s) ^ 6⌉₊ : ℝ) := by
    have hj := (Fintype.mem_piFinset.mp hm) j
    simp only [Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add] at hj
    exact_mod_cast abs_le.mpr hj
  let r : ℝ := (1 + H.s) ^ 6
  have hr : 1 ≤ r := one_le_pow₀ (by linarith [H.log])
  have hceil : (⌈r⌉₊ : ℝ) ≤ 2 * r :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ r)).le.trans (by linarith)
  have hnorm : euclNorm m.val ≤ 2 * (⌈r⌉₊ : ℝ) := by
    unfold euclNorm
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (⌈r⌉₊ : ℝ))]
    apply Real.sqrt_le_sqrt
    have h₀ : (m.val 0 : ℝ) ^ 2 ≤ (⌈r⌉₊ : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
    have h₁ : (m.val 1 : ℝ) ^ 2 ≤ (⌈r⌉₊ : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
    nlinarith
  exact hnorm.trans (by linarith)

theorem action_patch_small (m : spinActionPatch (1 + Real.log D.strength) 0) :
    euclNorm m.val ≤ H.s ^ 18 := by
  have hs : 0 ≤ H.s := by linarith [H.log]
  have hp : (1 + H.s) ^ 6 ≤ (2 * H.s) ^ 6 :=
    pow_le_pow_left₀ (by linarith) (by linarith [H.log]) _
  have h256 : 256 ≤ H.s ^ 2 := by nlinarith [H.log]
  calc
    _ ≤ 4 * (1 + H.s) ^ 6 := H.action_patch_radius m
    _ ≤ 4 * (2 * H.s) ^ 6 := by linarith
    _ = 256 * H.s ^ 6 := by ring
    _ ≤ H.s ^ 2 * H.s ^ 6 := mul_le_mul_of_nonneg_right h256 (by positivity)
    _ = H.s ^ 8 := by ring
    _ ≤ _ := H.pow_mono 8 18 (by decide)

theorem action_patch_inj :
    Set.InjOn H.T.proj (spinActionPatch (1 + Real.log D.strength) 0 : Set Lattice) := by
  intro x hx y hy he
  apply H.short_injective
  · exact (H.action_patch_small ⟨x, hx⟩).trans (H.pow_mono 18 19 (by decide))
  · exact (H.action_patch_small ⟨y, hy⟩).trans (H.pow_mono 18 19 (by decide))
  · exact he

theorem action_patch_inj_aux :
    Set.InjOn H.A.proj (spinActionPatch (1 + Real.log D.strength) 0 : Set Lattice) := by
  intro x hx y hy he
  apply H.short_injective_aux
  · exact (H.action_patch_small ⟨x, hx⟩).trans (H.pow_mono 18 19 (by decide))
  · exact (H.action_patch_small ⟨y, hy⟩).trans (H.pow_mono 18 19 (by decide))
  · exact he

theorem corresponding_action (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (p m : spinActionPatch (1 + Real.log D.strength) 0) :
    q (H.sourceSite Y v + H.T.proj (m.val - p.val)) =
      liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
        (H.A.proj v + H.A.proj (m.val - p.val)) := by
  let w := v + (m.val - p.val)
  have hw : euclNorm w ≤ H.s ^ 19 := by
    apply H.norm_to_small
    have h₁ := euclNorm_add_le v (m.val - p.val)
    have h₂ := euclNorm_add_le m.val (-p.val)
    rw [← sub_eq_add_neg, euclNorm_neg] at h₂
    have hnorm := H.near_norm (by decide : 1 ≤ 18) hv
    have hp := H.action_patch_small p
    have hm := H.action_patch_small m
    exact h₁.trans (by nlinarith [pow_nonneg (by linarith [H.log] : 0 ≤ H.s) 18])
  rw [sourceSite, ← map_add, ← map_add, add_assoc]
  exact (H.readInput Y q V w hw).symm

theorem joint_input_match {F : FormClass} {A : ℕ → ℝ} (hf : IsForm F D.form)
    (hg : D.grid.IsRegular A) (hn : 0 < n) (hv : D.grid.centreDist v 0 ≤ H.s ^ 18)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (τ : Bg.RotPlane n) :
    let q₁ := liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
    let V₁ := liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V
    liftBasisDeriv (H.sourceSite Y v, τ) (fun u => jointAction D X i u V) q =
      liftBasisDeriv (H.A.proj v, τ) (fun u => jointAction D (liftAux L D.strength) 0 u V₁) q₁ := by
  intro q₁ V₁
  let k : D.grid.block := ⟨v - D.grid.mat *ᵥ D.grid.index v,
    ObsEnergy.offset_mem H.lawful v⟩
  have hsite : H.T.siteOf D.grid H.U (H.sourceParent Y v) k = H.sourceSite Y v := by
    rw [sourceParent, siteOf_rep H.T H.U H.coarse, Matrix.mulVec_add]
    congr 1
    dsimp [k, sourceSite]
    abel
  have hsite' : H.A.siteOf D.grid H.B (H.commonParent v) k = H.A.proj v := by
    rw [commonParent, siteOf_rep H.A H.B H.auxCoarse]
    congr 1
    dsimp [k]
    abel
  have hblock := H.corresponding_block Y v hv q V
  have h := joint_input_deriv_eq D hf hg hn (by linarith [H.log])
    X (liftAux L D.strength) i 0 H.coarse H.auxCoarse q V q₁ V₁
    (H.sourceParent Y v) (H.commonParent v)
    k τ hblock.1 hblock.2 H.action_patch_inj H.action_patch_inj_aux
  dsimp only at h
  rw [hsite, hsite'] at h
  exact h (H.corresponding_action Y v hv q V)

include H in
theorem joint_output_match {A : ℕ → ℝ} (hg : D.grid.IsRegular A) (hn : 0 < n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (τ : Bg.RotPlane n) :
    let q₁ := liftCompleteInput D X i Y (liftGluingBlocks D X i Y) q V
    let V₁ := liftCompleteOutput D X i Y (liftGluingBlocks D X i Y) V
    liftBasisDeriv (Y, τ) (jointAction D X i q) V =
      liftBasisDeriv (0, τ) (jointAction D (liftAux L D.strength) 0 q₁) V₁ := by
  intro q₁ V₁
  have hv : D.grid.centreDist 0 0 ≤ H.s ^ 18 := by
    have h := (IndexSpread.proof D.grid H.lawful 0 0).2.1
    rw [H.lawful.origin, H.side] at h
    exact h.trans (H.side_le_log.trans (by simpa using H.pow_mono 1 18 (by decide)))
  have h := H.corresponding_block Y 0 hv q V
  simp only [sourceParent, commonParent, H.lawful.origin, map_zero, add_zero, H.U.proj_lift] at h
  exact joint_output_deriv_eq D hg hn X (liftAux L D.strength) i 0 q V q₁ V₁ Y 0 τ h.1 h.2

end PatchContext

end SigmaModel.LiftGluingProof

