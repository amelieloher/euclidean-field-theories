module

public import SigmaModel.Proofs.Pin.LocalBounds.Completion
public import SigmaModel.Proofs.Spin.Covariance.NearRows
public import SigmaModel.Proofs.Lift.Gluing.CommonRead

/-! Distances of lifted source and receiver labels in PinLocalBounds, L4517–L4549. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof Tools ObsTorus
open scoped Matrix

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    {H : Patch D X i} (R : TensorPatch H)

namespace TensorPatch

/-- The short relative fine displacement used in the tensor formula. -/
noncomputable def delta : Lattice :=
  open Classical in
  ∑ z ∈ spinWindow 0 ⌈H.s ^ 13⌉₊,
    if H.T.proj z = R.y - R.x ∧ euclNorm z ≤ H.s ^ 13 then z else 0

noncomputable abbrev xAux := auxAnchor D X i R.x

noncomputable abbrev yAux := H.A.proj (H.T.lift R.x - D.grid.mat *ᵥ
  LiftOneProof.anchor D X i R.x + R.delta)

omit [NeZero L] in
theorem delta_spec :
    H.T.proj R.delta = R.y - R.x ∧ euclNorm R.delta = H.T.dist R.x R.y := by
  classical
  obtain ⟨v, hv, hd⟩ := ObsTorus.exists_shortest H.T R.x R.y
  have hvn : euclNorm v ≤ H.s ^ 13 := hd.trans_le R.close
  have hmem : v ∈ spinWindow 0 ⌈H.s^13⌉₊ :=
    SpinCovarianceProof.mem_window_of_norm (by simpa using hvn.trans (Nat.le_ceil _))
  have hδ : R.delta = v := by
    unfold delta
    rw [Finset.sum_eq_single v]
    · simp [hv, hvn]
    · intro z hz hne
      split_ifs with h
      · exfalso
        apply hne
        apply LiftGluingProof.short_proj_eq H.T H.period.2 (h.1.trans hv.symm)
        have hpow : 0 < H.s^13 := by positivity [H.log]
        calc
          _ ≤ 2*H.s^13 := by linarith [h.2]
          _ < H.s^14 := by
            rw [pow_succ]
            nlinarith [mul_pos (show 0 < H.s-2 by linarith [H.log]) hpow]
          _ ≤ _ := pow_le_pow_right₀ (by linarith [H.log]) (by decide)
      · rfl
    · exact fun hn => (hn hmem).elim
  simpa [hδ] using And.intro hv hd

/-- The short pair displacement has identical length on the actual and auxiliary periods. -/
theorem pair_dist : H.A.dist R.xAux R.yAux = H.T.dist R.x R.y := by
  have hproj : H.A.proj R.delta = R.yAux - R.xAux := by
    simp only [yAux, xAux, auxAnchor, map_add]
    change H.A.proj R.delta = H.A.proj (H.T.lift R.x - D.grid.mat *ᵥ
      LiftOneProof.anchor D X i R.x) + H.A.proj R.delta -
      H.A.proj (H.T.lift R.x - D.grid.mat *ᵥ LiftOneProof.anchor D X i R.x)
    abel
  have hle := ObsTorus.dist_le H.A hproj
  obtain ⟨w, hw, hd⟩ := ObsTorus.exists_shortest H.A R.xAux R.yAux
  have hd' : euclNorm w ≤ H.s^13 := by
    rw [hd]
    exact hle.trans (R.delta_spec.2.trans_le R.close)
  have heq : w = R.delta := by
    apply LiftGluingProof.short_proj_eq H.A (LiftGluingProof.aux_long D
      (by linarith [H.log])) (hw.trans hproj.symm)
    have hpow : 0 < H.s^13 := by positivity [H.log]
    calc
      _ ≤ 2*H.s^13 := by linarith [R.delta_spec.2, R.close]
      _ < H.s^14 := by
        rw [pow_succ]
        nlinarith [mul_pos (show 0 < H.s-2 by linarith [H.log]) hpow]
      _ ≤ _ := pow_le_pow_right₀ (by linarith [H.log]) (by decide)
  rw [← hd, heq, R.delta_spec.2]

theorem source_dist (j : AuxCoarse D) :
    H.B.dist 0 j ≤ (liftAux L D.strength).liftParentDist D.grid 0 R.xAux j + L := by
  have h := LiftChordProof.parentDist_lower (liftAux L D.strength) H.lawful 0 H.auxCoarse
    R.xAux j
  rw [H.side_eq] at h
  change H.B.dist (D.chart.parent R.xAux) j * L ≤ _ at h
  rw [H.aux_parent] at h
  have hd := dist_nonneg H.B 0 j
  nlinarith [mul_le_mul_of_nonneg_left H.side hd]

theorem pull_dist (j : AuxCoarse D) :
    H.U.dist (H.T.blockOf D.grid H.U R.x) (pull D X i R.x j) ≤
      H.B.dist 0 j := H.pull_dist R.x j

end TensorPatch

end SigmaModel.PinLocalBoundsAux
