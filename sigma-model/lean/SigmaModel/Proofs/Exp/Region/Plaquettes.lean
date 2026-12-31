module

public import SigmaModel.Proofs.Exp.Region.Read
public import SigmaModel.Proofs.Exp.Energy.KernelGeometry

/-!
# Plaquette geometry for RegionFree (L1501)

All corners of a retained plaquette, including those of an isometry stencil,
are inside the read set.
-/

public section

namespace SigmaModel.ExpRegion

open ExpMarginals Bg.Polymer
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- The doubled position of a coarse row or plaquette. -/
@[expose] def nPos (h : RowOf G' ⊕ G') : Lattice :=
  Sum.elim (fun h => coarsePos X h.2) (fun Y => X.g.plaquettePlace (X.T'.lift Y)) h

private theorem coarse_lift (hc : X.T.IsCoarse X.g X.T') {a Y : Lattice} {i : Fin 2}
    {r : ℝ} (h : Close X.T a (X.g.coarsePlace (Y,i)) r) :
    Close X.T a (X.g.coarsePlace (X.T'.lift (X.T'.proj Y),i)) r := by
  let z := X.T'.lift (X.T'.proj Y) - Y
  have hz : X.T'.proj z = 0 := by simp [z,X.T'.proj_lift]
  have hp := (hc _).mpr ⟨z,hz,rfl⟩
  have he : X.g.coarsePlace (X.T'.lift (X.T'.proj Y),i) =
      X.g.coarsePlace (Y,i) + 2 • (X.g.mat *ᵥ z) := by
    have he : X.T'.lift (X.T'.proj Y) = Y + z := by dsimp [z]; abel
    rw [he]
    unfold StepGrid.coarsePlace
    have hv : edgePlace (Y+z,i) = edgePlace (Y,i) + 2 • z := by
      ext j
      simp [edgePlace]
      ring
    rw [hv,Matrix.mulVec_add,Matrix.mulVec_smul]
    ext j
    simp
    ring
  rw [he]
  simpa using h.shift (p := 0) (map_zero _) hp

theorem isoN_close (hc : X.T.IsCoarse X.g X.T') {h : RowOf G' ⊕ G'} {r : RowOf G'}
    (hn : X.ker.isoN h r ≠ 0) :
    Close X.T (nPos X h) (coarsePos X r.2) (cutRange X.M) := by
  classical
  obtain ⟨⟨j,z,i⟩,hz,hk⟩ := ObsEnergy.foldKernel_ne_zero hn
  change (j,X.T'.proj z,i) = r at hz
  have hd : placeDist (nPos X h) (X.g.coarsePlace (z,i)) ≤ cutRange X.M := by
    cases h <;> by_contra hn <;> exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift X hc (Close.plane hd)

theorem corner_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (Y : G')
    (Z : G') (hz : Z = Y ∨ Z = Y + X.T'.step 0 ∨ Z = Y + X.T'.step 1 ∨
      Z = Y + X.T'.step 0 + X.T'.step 1) :
    Close X.T (X.g.plaquettePlace (X.T'.lift Y)) (X.g.blockPlace (X.T'.lift Z))
      (5 * (X.g.side : ℝ)) := by
  have hbase : Close X.T (X.g.plaquettePlace (X.T'.lift Y))
      (X.g.blockPlace (X.T'.lift Y)) X.g.side :=
    Close.plane (EnergyLowerAt.plaquette_base_dist X.g hg _)
  have hstep (W : G') (j : Fin 2) : Close X.T (X.g.blockPlace (X.T'.lift W))
      (X.g.blockPlace (X.T'.lift (W + X.T'.step j))) (2 * (X.g.side : ℝ)) := by
    have h₁ := (coarse_base (T := X.T) hg (W,j)).symm.trans
      (coarse_tip hg hc (W,j))
    exact h₁.mono (by ring_nf; rfl)
  have hside := Nat.cast_nonneg (α := ℝ) X.g.side
  rcases hz with rfl | rfl | rfl | rfl
  · exact hbase.mono (by linarith)
  · exact (hbase.trans (hstep Y 0)).mono (by linarith)
  · exact (hbase.trans (hstep Y 1)).mono (by linarith)
  · exact ((hbase.trans (hstep Y 0)).trans (hstep (Y + X.T'.step 0) 1)).mono (by linarith)

theorem plaquettes_mono {B S : Finset G'} (h : S ⊆ B) :
    X.T'.plaquettesIn S ⊆ X.T'.plaquettesIn B := by
  classical
  intro Y hy
  obtain ⟨h₀,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h h₀,h h₁,h h₂,h h₃⟩

namespace ReadContext

variable {X} {B : Finset G'} {C : Finset (StepLabel G G')} {V : Config G' n}
  {q q' : Config G n} (h : ReadContext X B C V q q')

include h

theorem plaquette_read {a : Lattice} (ha : Core X C a) {Y : G'}
    (hY : Close X.T a (X.g.plaquettePlace (X.T'.lift Y)) (X.M / 4 : ℝ)) :
    Y ∈ X.T'.plaquettesIn (readBlocks X C) := by
  classical
  have hc (Z : G') (hz : Z = Y ∨ Z = Y + X.T'.step 0 ∨ Z = Y + X.T'.step 1 ∨
      Z = Y + X.T'.step 0 + X.T'.step 1) := h.block_near ha
    ((hY.trans (corner_close X h.grid h.coarse Y Z hz)).mono (by linarith [h.scale]))
  exact Finset.mem_filter.mpr ⟨hc Y (Or.inl rfl),
    hc _ (Or.inr (Or.inl rfl)),hc _ (Or.inr (Or.inr (Or.inl rfl))),
    hc _ (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem corner_weight_close {Y o : G'} (hw : cornerWeight X.T' Y o ≠ 0) :
    Close X.T (X.g.blockPlace (X.T'.lift o)) (X.g.plaquettePlace (X.T'.lift Y))
      (X.M / 16 : ℝ) := by
  classical
  have he : o = Y ∨ o = Y + X.T'.step 0 ∨ o = Y + X.T'.step 1 ∨
      o = Y + X.T'.step 0 + X.T'.step 1 := by
    by_contra! hn
    exact hw (by simp [cornerWeight,Ne.symm hn.1,Ne.symm hn.2.1,
      Ne.symm hn.2.2.1,Ne.symm hn.2.2.2])
  exact (corner_close X h.grid h.coarse Y o he).symm.mono (by linarith [h.scale])

end ReadContext
end SigmaModel.ExpRegion
