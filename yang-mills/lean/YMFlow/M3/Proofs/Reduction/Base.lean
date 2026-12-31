module

public import YMFlow.M3.Proofs.Reduction.W.Sp

/-!
# l.reduction, helper: the bundle of the vertices on one lattice, without stationarity

Adapted from `YMFlow.M3.Proofs.Ward.OneS` (proof of l.ward): the vertices of `W_{∞,0}`, `W_{∞,1}`, `𝒟` and the Haar
density on one lattice form the bundle `mkVD`, which is covariant (`cv_one`) and has the decay bounds by the distances
(`str_one`). Only the smoothness in `t` of the vertices is used, not the stationarity of `U^{(t)}`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

/-- The vertices of a local action are smooth in `t`. -/
theorem actCd_one (W : LocalTerms N c₀ Cj₀) (X : Lie N) : ActCd (Lib.Ward.PhL W X) :=
  ⟨fun i l => (Lib.Taylor.contDiff_tsum_dD W X (Lib.Ward.dL i) (l.map Lib.Ward.dL) 2).contDiffAt⟩

theorem fsp_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) :
    FSp X linkSites ptSites Lib.Misc.sL (Lib.Ward.vL X) (Lib.Ward.hL H X) (Lib.Ward.PhL W0 X) (Lib.Ward.PhL W1 X) where
  g := gaugeV_one H X
  gt := Lib.Ward.gaugeT_one H X
  gc := Lib.Ward.gaugeC_one H X
  a := actCd_one W0 X
  b := actCd_one W1 X
  ca := Lib.Ward.actCv_one W0 X
  cb := Lib.Ward.actCv_one W1 X
  da := Lib.Ward.actDc_one W0 X
  db := Lib.Ward.actDc_one W1 X
  sF := Lib.Ward.sok_link
  sG := Lib.Ward.sok_pt
  hF := Lib.Ward.isWt_link
  hG := Lib.Ward.isWt_pt
  hfin := Lib.Misc.finite_linksAt

/-- The bundle of the vertices on one lattice. -/
abbrev vOne (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) :
    Lib.Ward.VD (FLab N) (GLab N) :=
  Lib.Ward.VD.ofS (oneLattice W0 W1 H X) (Lib.Ward.wS linkSites) (Lib.Ward.wS ptSites) (fun φ => Lib.Misc.sL φ.1 ×ˢ Finset.univ) Lib.Ward.cCC

/-- **The decay bounds of the vertices on one lattice.** -/
theorem str_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) :
    Lib.Ward.Str (vOne W0 W1 H X) (fun p => midpt p.1) (fun p => ptR p.1) := by
  rw [vOne, Lib.Ward.ofS_one]
  exact (fsp_one W0 W1 H X).str (Lib.Ward.cell_one (N := N)).cel

/-- **The covariance of the vertices on one lattice.** -/
theorem cv_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) :
    Lib.Ward.CvOk X linkSites ptSites (vOne W0 W1 H X) := by
  rw [vOne, Lib.Ward.ofS_one]
  exact (fsp_one W0 W1 H X).cv

theorem fsp_zero (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) :
    FSp X linkSites ptSites Lib.Misc.sL (Lib.Ward.vL X) (fun _ _ _ => 0) (Lib.Ward.PhL W0 X) (Lib.Ward.PhL W1 X) where
  g := Lib.Ward.gaugeV_zero X
  gt := Lib.Ward.gaugeT_zero X
  gc := Lib.Ward.gaugeC_zero X
  a := actCd_one W0 X
  b := actCd_one W1 X
  ca := Lib.Ward.actCv_one W0 X
  cb := Lib.Ward.actCv_one W1 X
  da := Lib.Ward.actDc_one W0 X
  db := Lib.Ward.actDc_one W1 X
  sF := Lib.Ward.sok_link
  sG := Lib.Ward.sok_pt
  hF := Lib.Ward.isWt_link
  hG := Lib.Ward.isWt_pt
  hfin := Lib.Misc.finite_linksAt

theorem str_zero (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) :
    Lib.Ward.Str (Lib.Ward.vZ W0 W1 X) (fun p => midpt p.1) (fun p => ptR p.1) :=
  (fsp_zero W0 W1 X).str (Lib.Ward.cell_one (N := N)).cel

theorem cv_zero (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) :
    Lib.Ward.CvOk X linkSites ptSites (Lib.Ward.vZ W0 W1 X) :=
  (fsp_zero W0 W1 X).cv

/-- The bundle of one lattice is `vZ` up to the Haar part of `W2`. -/
theorem vOne_eq (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) :
    vOne W0 W1 H X = { Lib.Ward.vZ W0 W1 X with W2 := fun i j => Lib.Ward.tT fun t => Lib.Ward.PhL W1 X [i, j] t + Lib.Ward.vH2 (Lib.Ward.hL H X) i j t } := by
  rw [vOne, Lib.Ward.ofS_one]
  rfl

theorem vZ_W2 (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) (i j : FLab N) :
    (Lib.Ward.vZ W0 W1 X).W2 i j = Lib.Ward.tT (Lib.Ward.PhL W1 X [i, j]) := by
  show Lib.Ward.tT (fun t => Lib.Ward.PhL W1 X [i, j] t + Lib.Ward.vH2 (fun _ _ _ => (0 : ℝ)) i j t) = _
  congr 1
  funext t
  unfold Lib.Ward.vH2
  split_ifs <;> simp

end YMFlow.M3.Proofs.Reduction
