module

public import SigmaModel.Proofs.Step.LowExpansion.Readout

/-! Identification of the regional mean with the short plane affine expression (L2040–L2048). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open FarPrediction ExpCentreMean Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn ℝ n G G') (U : Config G' n)

/-- Affine source with the whole short stencil readout. -/
noncomputable def fullAffine (h : RowOf G ⊕ G') : Amb n :=
  h.elim (act (rowKer X.T.step X.S.c₀ X.ker.root) (fun y => (X.parent U y : Amb n)))
    (fun _ => 0) -
    act X.ker.isoM (act (rowKer X.T'.step X.S.c₀ X.ker.root') (fun Y => (U Y : Amb n))) h

variable {X U} {s : StepState n G G'} {o : G'} (D : ReadoutContext X s o U)

local notation "centre" => X.g.blockPlace (X.T'.lift o)

include D in
theorem regional_mean {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (K : G → G → ℝ) (x : G) (ho : X.T.blockOf X.g X.T' x = o)
    (hCov : ∀ y, X.covK s.B s.m x y = K x y) :
    X.mu s x = -tang (X.parent U x : Amb n)
      (act K (fun y => tang (X.parent U y : Amb n)
        (act (kerT X.rowK) (fullAffine X U) y)) x) := by
  classical
  have hSide : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have hParent := site_parent_within D.lawful D.coarse x
  rw [ho] at hParent
  have hx := free_of_close X s o D.lawful D.coarse D.region D.far
    (by linarith [D.scale]) (hParent.symm.mono (by linarith [D.scale]))
  have hxEq := D.parent_agree (hParent.symm.mono (by linarith [D.scale]))
  have hread (y : G) (hy : X.covK s.B s.m x y ≠ 0) :
      act (kerT X.rowK) (fullAffine X U) y =
        ∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h := by
    apply regional_kernel_at
    intro h hh
    have hnear := row_near_centre X s D.lawful D.coarse D.avg D.scale ho hy hh
    refine ⟨row_of_close X s o D.lawful D.coarse D.region D.far
      (by linarith [D.scale]) (by linarith [D.scale])
      (hnear.mono (by linarith [D.scale])), ?_⟩
    exact (D.regional_affine hg hnear).symm
  have houter : act K (fun y => tang (X.parent U y : Amb n)
      (act (kerT X.rowK) (fullAffine X U) y)) x =
      ∑ y ∈ X.free s.B s.m, X.covK s.B s.m x y • tang (X.parent s.V y : Amb n)
        (∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h) := by
    have he := regional_kernel_at K x (X.free s.B s.m)
      (fun y => tang (X.parent U y : Amb n)
        (act (kerT X.rowK) (fullAffine X U) y))
      (fun y => tang (X.parent s.V y : Amb n)
        (∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h))
      (fun y hy => by
        have hC : X.covK s.B s.m x y ≠ 0 := by rwa [hCov y]
        have hnear := (hParent.symm.trans (cov_within X s hC)).mono
          (show (X.g.side:ℝ) + X.range ≤ X.M/4 by linarith [range_le X,D.scale])
        exact ⟨free_of_close X s o D.lawful D.coarse D.region D.far
          (by linarith [D.scale]) (hnear.mono (by linarith [D.scale])),
          by rw [D.parent_agree hnear, hread y hC]⟩)
    rw [he]
    exact Finset.sum_congr rfl fun y _ => by rw [hCov y]
  rw [houter,hxEq]
  simp only [StepOn.mu, hx, dite_true, tangentMean, StepOn.matD, StepOn.matC]
  congr 2
  have he (y : G) : (∑ r : X.rows s.B s.m, X.rowK r y • X.affine s r) =
      ∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h :=
    Finset.sum_attach (X.rows s.B s.m) (fun h => X.rowK h y • X.affine s h)
  simp only [he]
  exact Finset.sum_attach (X.free s.B s.m) (fun y => X.covK s.B s.m x y •
    tang (X.parent s.V y : Amb n) (∑ h ∈ X.rows s.B s.m, X.rowK h y • X.affine s h))

end SigmaModel.LowExpansionAux

