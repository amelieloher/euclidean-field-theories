module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Del.RefinementEstimates.OneSample
import SigmaModel.Proofs.Del.RefinementEstimates.Windows
import SigmaModel.Proofs.Del.RefinementEstimates.ChangeAtDepth
import SigmaModel.Proofs.Del.PairedReverse.Tools
import SigmaModel.Proofs.Pred.Poincare.StripSparsity

/-!
# DelRefinementEstimates
P2:L4414–4466 and P2:L4467–4474. Reflected coarse patches implement the transfer
to the actual samples using the same-grid minimum locality of the valid chain.
-/

public section

namespace SigmaModel

open Compact Del Stiff DelRefinementEstimates

/-- The estimates of both actual samples at the fine and intermediate depths. -/
theorem DelRefinementEstimates.proof : DelRefinementEstimates.Stmt := by
  intro L r hr a η C₀ t₀ C_radius b₁ ha hη _ hC₀ ht₀ h_radius _
  have hL : 1 < L := by have := hr.2.1; omega
  have hL₀ : 0 < L := by omega
  obtain ⟨hα, hτ⟩ : 0 < r.α ∧ 0 < r.τzero := by unfold Rules.Valid at hr; tauto
  obtain ⟨Bchange, hchange₀, hrad_bound, hchange⟩ := change_bound hr hη h_radius hC₀.le ht₀
  obtain ⟨rate, A, c, Href, hrate, hac, hA, hc, hHref, href⟩ := chain_reference_estimates r hr
  obtain ⟨C, hC, hSparse⟩ := CutStripSparsity.proof r.α hα
  obtain ⟨M, B, hM₀, hB, hbudgets⟩ := choose_budgets r hr hrate hA.le ht₀
  have hmass : 0 ≤ CompactMargins.expMass rate :=
    (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)).trans
      (CompactMargins.site_exp_sum hrate (0 : Site 1 1))
  have hM : 0 ≤ M := (mul_nonneg hA.le hmass).trans hM₀
  let F := physicalCurvature rate r.cK A c r.τzero M (stripCoefficient L r.A r.E C)
  let B' := 4*B+48*r.τzero
  let lstar := 2*Bchange+6
  let G := max 1 (slopeConstant L (F 9) B')
  have hF (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
    have hS : 0 ≤ stripCoefficient L r.A r.E C := by unfold stripCoefficient; positivity
    exact physicalCurvature_nonneg hrate hA.le hc hS hx
  refine ⟨lstar, G, by dsimp [lstar]; linarith, le_max_left _ _,
    fun j => (hrad_bound j).trans (by dsimp [lstar]; linarith), ?_⟩
  intro rad hrad
  have hrad₀ : 0 ≤ rad := by dsimp [lstar] at hrad; linarith
  let Ccurv := F (100*(rad+10)+1)
  let Cgrad := summedGradient L (rad+1) Ccurv B'
  let Cval := summedValue L B'
  let C_R := 1+r.τzero+Ccurv+Cgrad+Cval
  have hcurv : 0 ≤ Ccurv := hF _ (by positivity)
  have hgrad : 0 ≤ Cgrad := by unfold Cgrad summedGradient gradientConstant B'; positivity
  have hval : 0 ≤ Cval := by
    have := (valueRate_mem hL).2
    unfold Cval summedValue B'
    exact div_nonneg (by positivity) (by linarith)
  have hCR : 0 < C_R := by dsimp only [C_R]; linarith
  have hCRτ : r.τzero ≤ C_R := by dsimp only [C_R]; linarith
  have hCRc : Ccurv ≤ C_R := by dsimp only [C_R]; linarith
  have hCRg : Cgrad ≤ C_R := by dsimp only [C_R]; linarith
  have hCRv : Cval ≤ C_R := by dsimp only [C_R]; linarith
  refine ⟨C_R, 1, hCR, le_rfl, ?_⟩
  intro j hj k hjk
  obtain ⟨m, Hbud, hHbud, hbud⟩ := hbudgets k
  obtain ⟨b, htail⟩ := residual_screen (k := k) hL.le hrate hA.le
  let s := Nat.ceil (1000*(rad+10)+(b : ℝ))
  have hs₀ : 1000*(rad+10)+(b : ℝ) ≤ s := Nat.le_ceil _
  obtain ⟨Hside, hHside, hsides⟩ := buffered_sides (k := k) (s := s) (m := m) hL.le hrad₀ ha
  let H₀ := max Href (max Hbud Hside)
  let window : ℝ := ((s+k*(2*m+2) : ℕ) : ℝ)+1
  have hwin : (s+k*(2*m+2) : ℕ) ≤ window := by dsimp [window]; linarith
  have hw : rad+4 < window := by
    have h : (s : ℝ) ≤ (s+k*(2*m+2) : ℕ) :=
      Nat.cast_le.mpr (Nat.le_add_right s (k*(2*m+2)))
    dsimp only [window]
    linarith only [hs₀, h, hrad₀, Nat.cast_nonneg (α := ℝ) b]
  refine ⟨window, H₀, hw, hHref.trans (le_max_left ..), fun H hH =>
    ⟨H, le_rfl, ?_⟩⟩
  intro β R hβ hR hS D hD i hi o u v hp
  have href₀ := href H β R ((le_max_left Href _).trans hH) D hD
  have hrows : ReferenceRows D rate A c := fun l =>
    ⟨(href₀ l).1, (href₀ l).2.1, (href₀ l).2.2.1, (href₀ l).2.2.2.1, (href₀ l).2.2.2.2.1⟩
  have hSide := hsides (r.schedule H β R) rfl hS
    ((le_max_right Hbud Hside).trans ((le_max_right Href _).trans hH)) hR
  have hsize l (_ : l ≤ k) :=
    (hSide (depthLevel i l).val (Nat.le_of_lt_succ (depthLevel i l).isLt)).1
  have hbig l (hl : l ≤ k) :=
    (hSide (depthLevel i l).val (Nat.le_of_lt_succ (depthLevel i l).isLt)).2 l hl
  have hbud' : StepBudgets r rate A t₀ M B k m (fun l => D.b (depthLevel i l).val) := by
    intro l hl
    have Hle := (le_max_left Hbud Hside).trans ((le_max_right Href _).trans hH)
    have hlev := Nat.le_of_lt_succ (depthLevel i (l+1)).isLt
    exact hbud l hl _ (Hle.trans (hD.2.2.2.1.2.2.1 _ hlev))
  have hey := one_sample hr D hD ⟨hrate,hac,hA.le,hc,hM,hC.le,hB.le⟩ hrows hSparse
    i o u v hp hrad₀ hs₀ hj hjk hwin hsize hbig htail hM₀ hbud'
  have hev := one_sample hr D hD ⟨hrate,hac,hA.le,hc,hM,hC.le,hB.le⟩ hrows hSparse
    i o v u (refinedPair_symm hp) hrad₀ hs₀ hj hjk hwin hsize hbig htail hM₀ hbud'
  obtain ⟨hu_ch, hu_curv, hu_slope, hu_grad, hu_val⟩ := hey
  obtain ⟨hv_ch, hv_curv, hv_slope, hv_grad, hv_val⟩ := hev
  have hchg := change_at_depth hi o u v (hchange H β R D hD i k o u v window hp)
  have hmid := hchg j hj hjk
  have hfine := hchg k (hj.trans hjk) le_rfl
  have hup (x : ℝ) (b' : ℝ) (hx : 0 ≤ x) (hb' : b' ≤ C_R) : b'*x ≤ C_R*x :=
    mul_le_mul_of_nonneg_right hb' hx
  have hpow l (p : ℝ) : 0 ≤ meshSpacing L l ^ p :=
    Real.rpow_nonneg (meshSpacing_pos hL₀ l).le p
  let := (r.schedule H β R).levelNeZero hS false (depthLevel i j)
  let := (r.schedule H β R).levelNeZero hS false (depthLevel i k)
  have hcurv_u : secondDifferenceSq (o (depthLevel i j)) (Nat.ceil (100*(rad+10)/meshSpacing L j))
      (u (depthLevel i j)) ≤ Ccurv*meshSpacing L j^(4/5 : ℝ) := by
    simpa only [MeshSequence.curvature, MeshSequence.centre, mesh_origin, chainSamples]
      using hu_curv
  have hcurv_v : secondDifferenceSq (o (depthLevel i j)) (Nat.ceil (100*(rad+10)/meshSpacing L j))
      (v (depthLevel i j)) ≤ Ccurv*meshSpacing L j^(4/5 : ℝ) := by
    simpa only [MeshSequence.curvature, MeshSequence.centre, mesh_origin, chainSamples]
      using hv_curv
  dsimp only
  refine ⟨?_, hbig k le_rfl, hbig j hjk, ?_, ?_, ?_, ?_,
    hcurv_u.trans (hup _ _ (hpow j _) hCRc), hcurv_v.trans (hup _ _ (hpow j _) hCRc),
    ?_, ?_, ?_,
    hu_grad.trans (hup _ _ (hpow j _) hCRg), hv_grad.trans (hup _ _ (hpow j _) hCRg), ?_⟩
  · intro x hx
    exact hfine x (fun hm => hx (DelPairedReverse.ball_mono (by
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ (meshSpacing_pos hL₀ k).le
      dsimp [lstar]
      linarith) hm))
  · exact fun e he => (hu_ch k le_rfl e he).trans (hup _ _ (hpow k _) hCRτ)
  · exact fun e he => (hv_ch k le_rfl e he).trans (hup _ _ (hpow k _) hCRτ)
  · exact fun e he => (hu_ch j hjk e he).trans (hup _ _ (hpow j _) hCRτ)
  · exact fun e he => (hv_ch j hjk e he).trans (hup _ _ (hpow j _) hCRτ)
  · exact fun z hz => (hu_slope z hz).trans (le_max_right ..)
  · exact fun z hz => (hv_slope z hz).trans (le_max_right ..)
  · exact affine_agreement (meshSpacing_pos hL₀ j) (meshSpacing_le_one hL.le j)
      hchange₀ hrad₀ (hbig j hjk) _ _ _ hmid
  · intro z hz
    exact ⟨(hu_val z hz).trans (hup _ _ (hpow j _) hCRv),
      (hv_val z hz).trans (hup _ _ (hpow j _) hCRv)⟩

end SigmaModel
