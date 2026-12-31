module

public import SigmaModel.Statements.Stiff.Grids
import SigmaModel.Proofs.Stiff.GridStrip.Schur
import SigmaModel.Proofs.Stiff.GridStrip.Inputs
import SigmaModel.Proofs.Stiff.GridStrip.Scalar
import SigmaModel.Proofs.Pred.Prediction.Closed.CutGridPrediction
import SigmaModel.Proofs.Pred.Distance.GridDistance
import SigmaModel.Proofs.Pred.ReferenceForm.Fold

/-!
# p.grad.grids, the strip bound of the output (`GridStrip`)

P2:L2935–2940, with the fixed-`Q` step L2897–2904 and the change of interval lengths
L2912–2933. The output discrepancy splits as `θ (K' - K̄') = Z + (S(K) - S̄)`, where
`Z = (θ K' - S(K)) - (θ K̄' - S̄)`. The second term is bounded by the Schur derivative and the
comparison of grids. The first is small in `b` and decays from the cuts, so a geometric mean gives
the strip weight. The comparison of predictions and the localized Hessian comparison are
hypotheses of `GridStrip.proof_of`.

The constants are fixed in the order of the statement: the output rate after the prediction rates,
then `A = 2 (1 + C₄)` with `C₄` from the change of intervals and `E = 4 C₃ + 1` with `C₃` from the
Schur derivative, then the strip scale, then `b₀` after `s₀`.
-/

public section

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.GridStrip
open scoped Matrix ENNReal

/-- `p.grad.grids/strip` from the comparison of predictions and the localized Hessian
comparison. -/
theorem GridStrip.proof_of (hcomp : GridPredictionComparison.Stmt)
    (hhess : IncrementHessian.Stmt) : GridStrip.Stmt := by
  intro φ hφ c B a h η hc hB ha hh hη
  obtain ⟨_, _, a₁, C₁, r, D, _, _, ha₁, hC₁, hr, hD, hpred⟩ :=
    CutGridPrediction.proof φ hφ c B h hc hB hh
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, B + C₁ + D = Bs := ⟨_, rfl⟩
  obtain ⟨as, has0, hasa, hasa₁, hasr⟩ : ∃ as : ℝ, 0 < as ∧ as ≤ a ∧ as ≤ a₁ ∧ as ≤ r :=
    ⟨min a (min a₁ r), lt_min ha (lt_min ha₁ hr), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hBBs : B ≤ Bs := by linarith only [hBs, hC₁, hD]
  have hBs0 : 0 < Bs := hB.trans_le hBBs
  obtain ⟨rc, hrc, hcmp⟩ := hcomp φ hφ c Bs as h hc hBs0 has0 hh
  obtain ⟨h', hh'0, hh'h, hh'a, hh'eq⟩ : ∃ h' : ℝ, 0 < h' ∧ h' ≤ h ∧ h' ≤ as / 2 ∧
      min h (as / 2) = h' :=
    ⟨_, lt_min hh (by positivity), min_le_left _ _, min_le_right _ _, rfl⟩
  obtain ⟨rate, hrate0, hrate1, hrate2, hrate3, hrate4⟩ : ∃ rate : ℝ, 0 < rate ∧
      rate ≤ r / 4 ∧ rate ≤ h / 16 ∧ rate ≤ as / 32 ∧ rate ≤ rc / 4 :=
    ⟨min (r / 4) (min (h / 16) (min (as / 32) (rc / 4))), lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨rate, 1, hrate0, one_pos, fun cK csp α hcK hcKr hcsp h8 hα hαr => ?_⟩
  have hcKh4 : cK < h / 4 := hcKr.trans_le (min_le_left _ _)
  have hcKrate : cK < rate := hcKr.trans_le (min_le_right _ _)
  have hcKh' : cK < h' / 16 := by
    have h1 : 16 * cK < min h (as / 2) :=
      lt_min (by linarith only [hcKrate, hrate2]) (by linarith only [hcKrate, hrate3, has0])
    linarith only [h1, hh'eq]
  have hαcK : α < cK / 8 := hαr.trans_le (min_le_left _ _)
  have hαrate : α < rate := hαr.trans_le (min_le_right _ _)
  -- the constants of the three estimates
  obtain ⟨Cd, hCd, hdist⟩ := CutGridDistance.proof.2 α hα
  obtain ⟨C₂, hC₂, Lc, _, hcmp⟩ := hcmp (h / 8) (2 * α) 1 1 (by positivity)
    (by linarith only [hh]) (by positivity)
    (lt_min (by linarith only [hαcK, hcKrate, hrate2])
      (by linarith only [hαrate, hrate4, hrc])) one_pos one_pos
  obtain ⟨CT, hCT, hTV⟩ := liftQ_variation hφ
  obtain ⟨aH, haH, hH⟩ := hhess η cK hη hcK
  obtain ⟨C4b, hC4b0, hC4b⟩ : ∃ C4b : ℝ, 0 ≤ C4b ∧
      C₂ + CT * Bs * Real.exp (4 * as) * Real.exp (2 * α) * (1 + 8 / as) = C4b :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨c₄, hc₄0, hcKc₄, hc₄eq⟩ : ∃ c₄ : ℝ, 0 < c₄ ∧ cK ≤ c₄ / 2 ∧
      min rc (as / 8) = c₄ := by
    refine ⟨_, lt_min hrc (by positivity), ?_, rfl⟩
    have h1 : 2 * cK ≤ min rc (as / 8) :=
      le_min (by linarith only [hcKrate, hrate4, hrc])
        (by linarith only [hcKrate, hrate3, has0])
    linarith only [h1]
  obtain ⟨Cf, hCf, hfibc⟩ := exists_fibreSum hc₄0
  obtain ⟨Cs, hCs, hfibs⟩ := exists_fibreSum (show 0 < h' / 2 by positivity)
  obtain ⟨C₄, hC₄0, hC₄⟩ : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ C4b * Cf = C₄ :=
    ⟨_, mul_nonneg hC4b0 hCf.le, rfl⟩
  obtain ⟨C₃, hC₃0, hC₃⟩ : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ schurConst D r cK Cd = C₃ :=
    ⟨_, schurConst_nonneg hCd.le, rfl⟩
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 < A ∧ A = 2 * (1 + C₄) := ⟨_, by positivity, rfl⟩
  obtain ⟨E, hE0, hE⟩ : ∃ E : ℝ, 0 < E ∧ E = 4 * C₃ + 1 := ⟨_, by positivity, rfl⟩
  refine ⟨A, E, hA0, hE0, ?_⟩
  -- the strip scale
  obtain ⟨L₁, _, hpred1⟩ := hpred cK csp α A E 1 hcsp h8 hcKh4 hα hαcK hA0 hE0.le one_pos
  obtain ⟨L₂, _, hpred2⟩ := hpred (h / 8) (h / 128) (h / 128) 1 1 1 (by positivity)
    (by linarith only [hh]) (by linarith only [hh]) (by positivity) (by linarith only [hh])
    one_pos zero_le_one one_pos
  obtain ⟨Lm, hLm, hscale⟩ := exists_scale (E := E) (r := r) (α := α) hcK haH has0
    (L₁ + L₂ + Lc + 10)
  refine ⟨Lm, by omega, fun L hL d hd τ C_L Creg hτ hCL hCreg s₀ => ?_⟩
  obtain ⟨BI, hBI0, hBI⟩ : ∃ BI : ℝ, 0 < BI ∧ 2 * (C_L + 1 + D + Bs) = BI :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨CI, hCI, hIH⟩ := hH (d + 1) (by omega) τ BI Creg csp hτ hBI0 hCreg hcsp s₀
  refine ⟨max 1 (C_L * (1 + Cs) * (2 * CI + C₄ + A * C₃ * (1 + E)) * (L : ℝ) ^ 2),
    le_max_left _ _, ?_⟩
  intro g gbar I Ibar hgL hg hgb hbL hbr hfine hcoarse F κ κ₀ κ' κ₀' b θ hb hθ1 hθ2 M₁ M' p
    hstep hplane Cbar hinv hpp hCbar K' Kbar' U' Ubar' hSR hSRbar hreg hregbar hmatch hsym hRB
    hKbar hdrift hSchur
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hIt, hIs, hstrip⟩ := hstep
  subst hgL
  have hsc := hscale g.L hL
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb0 : 0 < b := one_pos.trans_le hb1
  have hbig := (le_max_right _ _).trans hb
  have hL10 : 10 ≤ g.L := hsc.ten
  have hbL10 : 10 ≤ gbar.L := hbL ▸ hL10
  have hL2 : (2 : ℝ) ≤ g.L := by exact_mod_cast hg.2.1
  have hL0 : (0 : ℝ) < g.L := two_pos.trans_le hL2
  have hθ0 : 0 < θ := lt_of_lt_of_le one_half_pos hθ1
  have hfine3 : 3 ≤ g.fine := by
    obtain ⟨h3, _, hf, _, _⟩ := hg
    nlinarith only [h3, hf, hL10]
  -- the reference precision on the cut grid
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Matrix g.X g.X ℝ, K₀ = planeFold g.fine (convKer κ) := ⟨_, rfl⟩
  obtain ⟨_, _, hfold⟩ := CutReferenceFold.proof (h / 2) (by positivity)
  obtain ⟨hK₀t, hK₀s, _, _⟩ := hfold c B hc hB κ hplane g.fine hfine3
  rw [← hK₀] at hK₀t hK₀s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, G, hG, _, hGb, hGp, _, _, _,
      hGS⟩ := hpred2 g hg (by omega) κ K₀ hplane hK₀t hK₀s
    (hK₀ ▸ stripBound_self zero_le_one zero_le_one _)
  rw [hK₀, liftedK_self] at hG
  -- the actual precision and the segment
  have hIstrip : StripBound g.L α A E cK I.K K₀ := hK₀ ▸ hstrip
  have hseg := segment_bounds (φ := φ) (L := L₁) (r := r) (D := D) hg hK₀ hplane
    (fun g hg hLg κ K hk hKt hKs hst => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hCA, _, _, hP, _⟩ :=
        hpred1 g hg hLg κ K hk hKt hKs hst
      exact ⟨isUnit_iff_exists.mpr ⟨_, mul_eq_one_comm.mp hCA, hCA⟩, hP⟩)
    (by omega) hK₀t hK₀s hIt hIs hIstrip
  have hIpred : g.PredictionBound φ I.K r D := by
    have h := (hseg 1 (by simp)).2
    rwa [one_smul, add_sub_cancel] at h
  -- the reference grid
  have href : Reference φ gbar κ Cbar as Bs :=
    reference_of hφ hgb hbL10 hbr hB hh has0 hBBs hasa hplane hinv hpp
      (hbL.symm ▸ hCbar)
  -- the output form against the reference correction
  obtain ⟨_, _, hκ's, _, hκ'sym, _⟩ := hRB
  obtain ⟨hfb, hκ'b⟩ := output_form (cK := cK) href hh'0 hh'h hh'a hCL.le hb1 hθ1
    (by linarith only [hcKh', hh'0, hcK]) hκ's hκ'sym hdrift
  have hκ'BI (x : Lattice) : |κ' x| ≤ BI * Real.exp (-2 * cK * stepNorm x) :=
    (hκ'b x).trans (mul_le_mul_of_nonneg_right (by linarith only [hBI, hD]) (Real.exp_nonneg _))
  have hK'b (x y : g.Y) : |K' x y| ≤ BI * Real.exp (-2 * cK * siteDist x y) :=
    (output_hessian hφ hg hL10 hD.le hCL.le hb1 hθ1 hcK.le
      (by linarith only [hcKrate, hrate1, hr]) hIpred hSchur x y).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hBI, hBs0]) (Real.exp_nonneg _))
  have hκ'exp : Summable (fun y => |κ' y| * Real.exp (2 * cK * stepNorm y)) := by
    refine hκ's.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith only [hcKh4, hcK]) (Nat.cast_nonneg _)
  have hhessbar : IsScalarHessian Ubar' (planeFold gbar.coarse (convKer κ')) :=
    hKbar ▸ hSRbar.2.2.1
  have hH' := hIH g.coarse gbar.coarse hg.1 hcoarse U' Ubar' K' κ' hreg hregbar hSR.2.2.1
    hhessbar hκ'exp hκ'BI hK'b hsym hmatch
  -- the change of intervals
  have hcmpG : PredictionComparison g gbar φ G Cbar (2 * α) rc C₂ := by
    refine homogeneous_comparison (B := B) (h := h) (c := c) (a := a) (as := as) (a₁ := a₁)
      (C₁ := C₁) (r := r) (D := D) (Bs := Bs) ?_ hK₀ hplane hK₀t hK₀s hG hinv hGp hGb
      href.prediction (hbL.symm ▸ hCbar) hC₁.le hB.le hasa hasa₁ hasr hD.le hBs
    exact hcmp g gbar hg hgb hbL hbr (by omega)
  have hcol (W Y : Lattice) : |LiftSchur g φ G W Y - LiftSchur gbar φ Cbar W Y| ≤
      C4b / g.L * Real.exp (-(2 * α) * cutDistance ((Periods.square g.coarse g.coarse).proj Y) /
        g.L) * Real.exp (-c₄ * stepNorm (W - Y)) := by
    have h := change_column hφ has0 hBs0.le hC₂.le hCT.le (show 0 ≤ 2 * α by positivity) hTV
      hg hgb hL10 hbL hbr hsc.shift href.prediction hcmpG W Y
    rwa [hC4b, hc₄eq] at h
  -- the strip bound
  intro y z
  have hS1 := schur_difference hg φ (K₀ := K₀) (K₁ := I.K) (α := α) (A := A) (E := E) (cK := cK)
    (r := r) (Dp := D) (Cd := Cd) hA0.le hE0.le hcK hr hD.le hCd.le hα
    (by linarith only [hαcK, hcKrate, hrate1, hr])
    (by linarith only [hcKrate, hrate1, hr]) hsc.path hK₀t hIt hK₀s hIs hIstrip
    (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2) (fun X => (hdist g hg X).1)
    (fun X => (hdist g hg X).2.1) y z
  rw [hC₃] at hS1
  have hS2 : |GridSchur g φ K₀ y z - planeFold g.coarse (LiftSchur gbar φ Cbar) y z| ≤
      C₄ / g.L * Real.exp (-(2 * α) * cutDistance y / g.L) *
        Real.exp (-cK * siteDist y z) := by
    have h := reference_change (G := G) href hfibc (div_nonneg hC4b0 hL0.le) hK₀t hGS hcol y z
    rw [← hC₄, mul_div_right_comm]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have h' := mul_le_mul_of_nonneg_right hcKc₄ (Nat.cast_nonneg (α := ℝ) (siteDist y z))
    linarith only [h']
  have hEb : |θ * planeFold g.coarse (convKer κ') y z -
      planeFold g.coarse (LiftSchur gbar φ Cbar) y z| ≤
      C_L / b * Cs * Real.exp (-4 * cK * siteDist y z) := by
    have h := reference_error href hfibs (div_nonneg hCL.le hb0.le) hθ0.ne' hfb
      (R := g.coarse) NeZero.one_le y z
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith only [hcKh']) (Nat.cast_nonneg _)
  have hHyz : |K' y z - planeFold g.coarse (convKer κ') y z| ≤
      CI * Real.exp (-aH * (cutDistance y + siteDist y z)) := hH' y z
  exact entry_bound hθ1 hθ2 hL2 hC₃0 hC₄0 hCI.le hCs.le hCL.le hA hE hsc.amplitude hb0 hbig
    hα.le hcK.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) haH.le hsc.hessian hS1 hS2
    (hSchur y z) hEb hHyz

end SigmaModel
