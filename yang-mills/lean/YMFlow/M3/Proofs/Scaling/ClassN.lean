module

public import YMFlow.M3.Proofs.Scaling.ClassG
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import YMFlow.Paper.Defs.AppBFun
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import YMFlow.Lib.Gaussian.Gaussian04
import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor08
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor37
import YMFlow.Lib.Torus.Torus05
import YMFlow.Lib.Torus.Torus09

/-!
# x.scaling, helper: `𝒩_f = 𝒮_f𝒟_f* = b⁻³N̊_R + O₋₁`

`𝒟` for `X/b²` is the `fluxScale` of `𝒟` for `X`, so `𝒮_f𝒟_f* = (𝒮_{bR}𝒟*)` at the flux `b⁻²t`. The residual
`F_R = (𝒮_{bR}𝒟*).fluxScale b - ofFrame(b⁻³N̊_R)` from fine points to fine links commutes with the coarse magnetic
translations and with `ad_X` (`MulJ`: `𝒮` commutes with them, `𝒟*` is the centred difference in transport frames); at
coarse distance `≥ 1` its coefficients are `b^{-2j}FN(by)` (l.kernels (i) at `bR` and `N̊_{bR}(bx) = b⁻³N̊_R(x)` at the
flux `b⁻²t`); for a fixed pair they are affine in `log R` (l.kernels (ii) for `𝒮`, the two-term sum of `𝒮𝒟*`, and
`N̊_R = N̊_1 + (log R / log 2)(N̊_2 - N̊_1)`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

section FSN

variable {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}

theorem comm_SD (hGS : IsFundSol W0 X G S) {R : ℝ} (hR : 2 ≤ R) :
    ((S R).mul (Dker0 X).adj).CommMagnetic X ptSites linkSites ∧ ((S R).mul (Dker0 X).adj).CommColourX X :=
  ⟨Lib.SUChart.commMagnetic_mul (fs_magS hGS hR) (Lib.SUChart.commMagnetic_adj X) (Lib.SUChart.endSupp_adj X),
    Lib.SUChart.commColourX_mul (Lib.SUChart.commColourX_of_commCentraliser (fs_centS hGS hR)) (Lib.SUChart.commColourX_adj X) (Lib.SUChart.endSupp_adj X)⟩

theorem jAff_frameS (hGS : IsFundSol W0 X G S) (x y : Pt ℤ) :
    Lib.SUChart.JAff (fun R t => (S R).frame X ptSites ptSites t x y) := by
  obtain ⟨-, -, h3⟩ := hGS
  refine ⟨fun R _ => Lib.Taylor.smM_frame X _ _ _ _ _, fun k hk α β => ?_⟩
  refine Lib.SUChart.affLog_of_deriv (c := taylorCoeff k fun t => Sdot X t (ptR x - ptR y) α β) fun R hR => ?_
  exact (h3 R hR ⟨k, by omega⟩).2 x y α β

theorem jAff_evalS (hGS : IsFundSol W0 X G S) (x y : Pt ℤ) : Lib.SUChart.JAff (fun R t => (S R).eval t x y) := by
  refine ((jAff_frameS hGS x y).mul_left (Lib.Taylor.smM_Upsilon X (ptR x) (ptR y))).congr fun R _ => ?_
  refine Lib.SUChart.JEq.of_eq ((Lib.Taylor.smM_Upsilon X _ _).mul (Lib.Taylor.smM_frame X _ _ _ _ _)) fun t => ?_
  change Upsilon X t (ptR x) (ptR y) * (Upsilon X t (ptR y) (ptR x) * (S R).eval t x y) = _
  rw [← Matrix.mul_assoc, Lib.SUChart.Upsilon_inv, Matrix.one_mul]

/-- **The coefficients of `𝒮_R𝒟*` in transport frames are affine in `log R`.** -/
theorem jAff_frameSD (hGS : IsFundSol W0 X G S) (x : Pt ℤ) (e : Link ℤ) :
    Lib.SUChart.JAff (fun R t => ((S R).mul (Dker0 X).adj).frame X ptSites linkSites t x e) := by
  have h1 : Lib.SUChart.JAff (fun R t => Lib.SUChart.endSum (S R) (Dker0 X).adj t x e) :=
    ((jAff_evalS hGS x e.1).mul_right (Lib.Taylor.smM_eval _ _ _)).add ((jAff_evalS hGS x e.tgt).mul_right (Lib.Taylor.smM_eval _ _ _))
  refine (h1.mul_left (Lib.Taylor.smM_Upsilon X (midpt e) (ptR x))).congr fun R _ => ?_
  exact (Lib.SUChart.JEq.refl (Lib.Taylor.smM_Upsilon X _ _)).mul (Lib.SUChart.jEq_mul_endSum (Lib.SUChart.endSupp_adj X) x e)

end FSN

/-! ## The residual of `𝒩` -/

section NRes

variable {b : ℕ} {X : Lie N}

/-- The continuum part `b⁻³N̊_R` from the fine points to the fine links. -/
def FrN (b : ℕ) (X : Lie N) (R : ℝ) : ℝ → Pt ℤ → Link ℤ → LieEnd N := fun t x e' =>
  ((b : ℝ) ^ 3)⁻¹ • extZero (Ncirc X t R e'.2) ((finePtSites b).pos x - (fineLinkSites b).pos e')

/-- The residual. -/
def FfN (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (b : ℕ) (X : Lie N) (R : ℝ) : TKer N (Pt ℤ) (Link ℤ) :=
  ((S (b * R)).mul (Dker0 X).adj).fluxScale b - TKer.ofFrame X (finePtSites b) (fineLinkSites b) (FrN b X R)

theorem FfN_eq (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (b : ℕ) (X : Lie N) :
    (fun R => ((S (b * R)).fluxScale b).mul (Dker0 (fineX b X)).adj -
      TKer.ofFrame X (finePtSites b) (fineLinkSites b) (FrN b X R)) = FfN S b X := by
  funext R
  rw [FfN, Lib.Gaussian.Dker0_fineX, Lib.Gaussian.fluxScale_adj, Lib.Gaussian.fluxScale_mul]

theorem smM_FrN (b : ℕ) (X : Lie N) {R : ℝ} (hR : 0 < R) (x : Pt ℤ) (e' : Link ℤ) :
    Lib.Taylor.SmM (fun t => FrN b X R t x e') := by
  by_cases hd : (finePtSites b).pos x - (fineLinkSites b).pos e' = 0
  · simp only [FrN, hd, extZero_eq]
    exact Lib.Taylor.SmM.const _
  · simp only [FrN, extZero_ne _ hd]
    exact Lib.Taylor.SmM.smul contDiff_const (smM_Ncirc X hR hd _)

theorem commute_FrN (b : ℕ) (X : Lie N) {R : ℝ} (hR : 0 < R) (t : ℝ) (x : Pt ℤ) (e' : Link ℤ) :
    Commute (FrN b X R t x e') (adMat X) := by
  by_cases hd : (finePtSites b).pos x - (fineLinkSites b).pos e' = 0
  · simp only [FrN, hd, extZero_eq, smul_zero]
    exact Commute.zero_left _
  · simp only [FrN, extZero_ne _ hd]
    exact (commute_Ncirc X t hR hd _).smul_left _

theorem FrN_shift (hb : 1 ≤ b) (X : Lie N) (R t : ℝ) (u : Pt ℤ) (x : Pt ℤ) (e' : Link ℤ) :
    FrN b X R t ((finePtSites b).shift u x) ((fineLinkSites b).shift u e') = FrN b X R t x e' := by
  simp only [FrN]
  rw [shiftPos_finePt hb u x, shiftPos_fineLink hb u e', add_sub_add_right_eq_sub]
  rfl

variable {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}

theorem comm_FfN (hGS : IsFundSol W0 X G S) (hb : 1 ≤ b) {R : ℝ} (hR : 2 ≤ R) :
    (FfN S b X R).CommMagnetic X (finePtSites b) (fineLinkSites b) ∧ (FfN S b X R).CommColourX X := by
  have hbR := two_le_bR hb hR
  have hR0 : (0 : ℝ) < R := by linarith
  obtain ⟨hm, hc⟩ := comm_SD hGS hbR
  exact ⟨Lib.Torus.commMagnetic_sub (Lib.Resolvent.commMagnetic_fine hb (Lib.Resolvent.isFine_pt b) (Lib.Resolvent.isFine_link b) hm)
    (Lib.Torus.commMagnetic_ofFrame (shiftPos_finePt hb) (shiftPos_fineLink hb) (smM_FrN b X hR0)
      (commute_FrN b X hR0) (fun t u x e' => FrN_shift hb X R t u x e')),
    Lib.Misc.commColourX_sub (Lib.Resolvent.commColourX_fluxScale hc b)
      (Lib.Torus.commColourX_ofFrame _ _ (smM_FrN b X hR0) (commute_FrN b X hR0))⟩

theorem tc_frame_FfN {R : ℝ} (hR : 0 < R) (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (FfN S b X R).frame X (finePtSites b) (fineLinkSites b) t x e' α β) =
      Lib.Gaussian.cb b ^ (j : ℕ) * taylorCoeff j (fun t =>
        ((S (b * R)).mul (Dker0 X).adj).frame X ptSites linkSites t x e' α β) -
        Lib.Taylor.tcM_Scaling j (fun t => FrN b X R t x e') α β := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have h : Lib.Taylor.tcM_Scaling j (fun t => (FfN S b X R).frame X (finePtSites b) (fineLinkSites b) t x e') =
      Lib.Gaussian.cb b ^ (j : ℕ) • Lib.Taylor.tcM_Scaling j (fun t => ((S (b * R)).mul (Dker0 X).adj).frame X ptSites linkSites t x e') -
        Lib.Taylor.tcM_Scaling j (fun t => FrN b X R t x e') := by
    simp only [FfN, Lib.Gaussian.frame_sub]
    rw [Lib.Taylor.tcM_sub (Lib.Taylor.smM_frame _ _ _ _ _ _) (Lib.Taylor.smM_frame _ _ _ _ _ _) hj, Lib.Resolvent.tcM_frame_fine (Lib.Resolvent.isFine_pt b) (Lib.Resolvent.isFine_link b),
      Lib.Taylor.tcM_frame_ofFrame _ _ _ _ _ _ (smM_FrN b X hR x e') j]
  have h' := congrArg (fun M : LieEnd N => M α β) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h'
  exact h'

theorem tc_FrN_ne (R : ℝ) (j : ℕ) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N)
    (hy : (finePtSites b).pos x - (fineLinkSites b).pos e' ≠ 0) :
    Lib.Taylor.tcM_Scaling j (fun t => FrN b X R t x e') α β = ((b : ℝ) ^ 3)⁻¹ * taylorCoeff j (fun t =>
      Ncirc X t R e'.2 ((finePtSites b).pos x - (fineLinkSites b).pos e') α β) := by
  simp only [Lib.Taylor.tcM_Scaling, FrN, extZero_ne _ hy, Matrix.smul_apply, smul_eq_mul]
  exact Lib.Taylor.taylorCoeff_const_mul _ _ _

/-- The scaling of `N̊` in coefficients: `b^{-2j}[t^j]N̊_{bR}(by) = b⁻³[t^j]N̊_R(y)`. -/
theorem tc_Ncirc_scale (hb : 1 ≤ b) (X : Lie N) (R : ℝ) (j : ℕ) (i : Dir) (y : Dir → ℝ) (α β : LieIdx N) :
    Lib.Gaussian.cb b ^ j * taylorCoeff j (fun t => Ncirc X t (b * R) i ((b : ℝ) • y) α β) =
      ((b : ℝ) ^ 3)⁻¹ * taylorCoeff j (fun t => Ncirc X t R i y α β) := by
  rw [← Lib.Taylor.taylorCoeff_comp_mul (Lib.Gaussian.cb b) (fun t => Ncirc X t (b * R) i ((b : ℝ) • y) α β)]
  have e : (fun t => Ncirc X (Lib.Gaussian.cb b * t) (b * R) i ((b : ℝ) • y) α β) =
      fun t => ((b : ℝ) ^ 3)⁻¹ * Ncirc X t R i y α β := by
    funext t
    have h := Ncirc_scale hb X t R i y
    rw [Lib.Gaussian.Ncirc_fineX] at h
    rw [h, Matrix.smul_apply, smul_eq_mul]
  rw [e, Lib.Taylor.taylorCoeff_const_mul]

theorem long_FfN (hb : 1 ≤ b) (FN : Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hFN : ∀ (j : Fin 3) R, 2 ≤ R → ∀ (x : Pt ℤ) (e' : Link ℤ) α β, 1 ≤ enorm4 (ptR x - midpt e') →
      taylorCoeff j (fun t => (((S R).mul (Dker0 X).adj).frame X ptSites linkSites t x e' -
        Ncirc X t R e'.2 (ptR x - midpt e')) α β) = FN j e'.2 α β (ptR x - midpt e'))
    {R : ℝ} (hR : 2 ≤ R) (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N)
    (h1 : 1 ≤ enorm4 ((finePtSites b).pos x - (fineLinkSites b).pos e')) :
    taylorCoeff j (fun t => (FfN S b X R).frame X (finePtSites b) (fineLinkSites b) t x e' α β) =
      Lib.Gaussian.cb b ^ (j : ℕ) * FN j e'.2 α β ((b : ℝ) • ((finePtSites b).pos x - (fineLinkSites b).pos e')) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  set y := (finePtSites b).pos x - (fineLinkSites b).pos e' with hydef
  have hm : ptR x - midpt e' = (b : ℝ) • y := fine_diff' b hb _ _
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hy0 : y ≠ 0 := fun h => by rw [h] at h1; simp [enorm4, esq] at h1; linarith
  have hmy : 1 ≤ enorm4 (ptR x - midpt e') := by
    rw [hm, Lib.Misc.enorm4_smul (by linarith)]
    nlinarith [Lib.Misc.enorm4_nonneg y]
  have hm0 : ptR x - midpt e' ≠ 0 := fun h => by rw [h] at hmy; simp [enorm4, esq] at hmy; linarith
  have hbR := two_le_bR hb hR
  have hF := hFN j (b * R) hbR x e' α β hmy
  rw [tc_sub_apply (Lib.Taylor.smM_frame X ptSites linkSites _ x e') (smM_Ncirc X (by linarith) hm0 e'.2) hj] at hF
  rw [tc_frame_FfN (by linarith) j x e' α β, tc_FrN_ne R j x e' α β hy0, ← hm]
  have hs := tc_Ncirc_scale hb X R j e'.2 y α β
  rw [← hm] at hs
  rw [← hs, ← hF]
  ring

theorem affLog_FfN (hGS : IsFundSol W0 X G S) (hb : 1 ≤ b) (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ)
    (α β : LieIdx N) :
    Lib.SUChart.AffLog (fun R => taylorCoeff j (fun t => (FfN S b X R).frame X (finePtSites b) (fineLinkSites b) t x e' α β)) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hSD : Lib.SUChart.AffLog (fun R => taylorCoeff j (fun t =>
      ((S R).mul (Dker0 X).adj).frame X ptSites linkSites t x e' α β)) :=
    (jAff_frameSD hGS x e').2 j hj α β
  have hFr : Lib.SUChart.AffLog (fun R => Lib.Taylor.tcM_Scaling j (fun t => FrN b X R t x e') α β) := by
    by_cases hd : (finePtSites b).pos x - (fineLinkSites b).pos e' = 0
    · refine (Lib.SUChart.AffLog.const 0).congr fun R _ => ?_
      simp only [Lib.Taylor.tcM_Scaling, FrN, hd, extZero_eq, smul_zero, Matrix.zero_apply]
      simp [taylorCoeff]
    · have hS : ∀ R, Lib.Taylor.SmM (fun t => if 0 < R then FrN b X R t x e' else 0) := by
        intro R
        by_cases hR : 0 < R
        · simp only [hR, if_true]
          exact smM_FrN b X hR x e'
        · simp only [hR, if_false]
          exact Lib.Taylor.SmM.const _
      refine (affLog_tc_of_log hS (fun R hR t => ?_) hj α β).congr fun R hR => ?_
      · have hR0 : (0 : ℝ) < R := by linarith
        simp only [hR0, one_pos, two_pos, if_true, FrN, extZero_ne _ hd]
        rw [Ncirc_log X t hR0 hd]
        module
      · have hR0 : (0 : ℝ) < R := by linarith
        simp only [hR0, if_true]
        rfl
  refine ((hSD.comp_mul hb1).const_mul (Lib.Gaussian.cb b ^ (j : ℕ))).sub hFr |>.congr fun R hR => ?_
  exact tc_frame_FfN (by linarith) j x e' α β

/-- **`𝒩_f = b⁻³N̊_R + O₋₁`.** -/
theorem isClassO_N (hGS : IsFundSol W0 X G S) (hb : 1 ≤ b) :
    IsClassO X (JSpace.fineP.sites b) (JSpace.fineL.sites b) (JSpace.fineP.typ b) (JSpace.fineL.typ b) (-1)
      (FfN S b X) := by
  obtain ⟨-, h2, -⟩ := id hGS
  choose FG FS FN hFG hFS hFN hR using h2
  have hFNl : ∀ (j : Fin 3) R, 2 ≤ R → ∀ (x : Pt ℤ) (e' : Link ℤ) α β, 1 ≤ enorm4 (ptR x - midpt e') →
      taylorCoeff j (fun t => (((S R).mul (Dker0 X).adj).frame X ptSites linkSites t x e' -
        Ncirc X t R e'.2 (ptR x - midpt e')) α β) = FN j e'.2 α β (ptR x - midpt e') :=
    fun j R hR' x e' α β h => (hR j R hR').2.2 x e' α β h
  show IsClassO X (finePtSites b) (fineLinkSites b) (JSpace.fineP.typ b) (JSpace.fineL.typ b) (-1) (FfN S b X)
  refine isClassO_assemble (fun R hR' => comm_FfN hGS hb hR')
    (fun j τ τ' α β y => Lib.Gaussian.cb b ^ (j : ℕ) * FN j (τ'.2.2.getD 0) α β ((b : ℝ) • y))
    (fun j τ τ' α β => contDiff_scaled (hFN j _ α β).1 _ _)
    (fun q => (long_bound_family (a := -1) (a' := -5) (D := Dir) (by norm_num) hb
      (fun j _ d' α β => FN j d' α β) (fun j _ d' α β => hFN j d' α β) q).imp
      fun K hK j τ τ' α β y hy R hR' C hC => hK j 0 _ α β y hy R hR' C hC)
    (fun R hR' j x e' α β h => long_FfN hb FN hFNl hR' j x e' α β h)
    (short_bound_generic (shiftPos_finePt hb) (shiftPos_fineLink hb) (fun R hR' => comm_FfN hGS hb hR')
      (repPL b) (repPL_finite b) (rep_PL hb) (affLog_FfN hGS hb))

end NRes

end YMFlow.M3.Proofs.Scaling
