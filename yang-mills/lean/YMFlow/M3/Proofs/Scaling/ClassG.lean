module

public import YMFlow.M3.Proofs.Scaling.Bounds
public import YMFlow.M3.Proofs.Scaling.Short
public import YMFlow.M3.Proofs.Scaling.ContR
public import YMFlow.M3.Statements.Common
public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import YMFlow.Lib.Gaussian.Gaussian04
import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor08
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor37
import YMFlow.Lib.Torus.Torus05
import YMFlow.Lib.Torus.Torus09

/-!
# x.scaling, helper: `𝒢_f = 𝔰G̊_R𝔰* + O₀`

The residual `F_R = (𝒢_{bR}).fluxScale b - ofFrame(b⁻²G̊_R)` on the fine links in coarse units. It commutes with the
coarse magnetic translations and with `ad_X`. Its coefficient `[t^j]` in transport frames is
`b^{-2j}[t^j](𝒢_{bR} in frames) - b⁻²[t^j]G̊_R(y)`; at coarse distance `|y| ≥ 1` (fine distance `≥ 1`) this is exactly
`b^{-2j}FG(by)` (l.kernels (i) at `bR` and the scaling of `G̊`); for a fixed pair it is affine in `log R`
(l.kernels (ii) and `G̊_R = G̊_1 + (log R / log 2)(G̊_2 - G̊_1)`), and shifts reduce the pairs at distance `≤ 1` to a
finite set.
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M3.Proofs.Scaling

open YMFlow

variable {N : ℕ}

/-! ## Components of `IsFundSol` -/

section FS

variable {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}

theorem fs_magG (h : IsFundSol W0 X G S) {R : ℝ} (hR : 2 ≤ R) : (G R).CommMagnetic X linkSites linkSites := by
  obtain ⟨h1, -, -⟩ := h
  exact (h1 R hR).2.2.1

theorem fs_magS (h : IsFundSol W0 X G S) {R : ℝ} (hR : 2 ≤ R) : (S R).CommMagnetic X ptSites ptSites := by
  obtain ⟨h1, -, -⟩ := h
  exact (h1 R hR).2.2.2.1

theorem fs_centG (h : IsFundSol W0 X G S) {R : ℝ} (hR : 2 ≤ R) : (G R).CommCentraliser X := by
  obtain ⟨h1, -, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h1 R hR
  exact h

theorem fs_centS (h : IsFundSol W0 X G S) {R : ℝ} (hR : 2 ≤ R) : (S R).CommCentraliser X := by
  obtain ⟨h1, -, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h1 R hR
  exact h

end FS

theorem tc_sub_apply {M M' : ℝ → LieEnd N} (hM : Lib.Taylor.SmM M) (hM' : Lib.Taylor.SmM M') {n : ℕ} (hn : n ≤ 2)
    (α β : LieIdx N) : taylorCoeff n (fun t => (M t - M' t) α β) =
      taylorCoeff n (fun t => M t α β) - taylorCoeff n (fun t => M' t α β) := by
  have h := congrArg (fun A : LieEnd N => A α β) (Lib.Taylor.tcM_sub hM hM' hn)
  simp only [Matrix.sub_apply] at h
  exact h

theorem two_le_bR {b : ℕ} (hb : 1 ≤ b) {R : ℝ} (hR : 2 ≤ R) : 2 ≤ (b : ℝ) * R := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

theorem extZero_ne {κ : Type} [Zero κ] (F : (Dir → ℝ) → κ) {x : Dir → ℝ} (hx : x ≠ 0) : extZero F x = F x := by
  simp [extZero, hx]

theorem extZero_eq {κ : Type} [Zero κ] (F : (Dir → ℝ) → κ) : extZero F 0 = 0 := by
  simp [extZero]

/-! ## The residual of `𝒢` -/

section G

variable {b : ℕ} {X : Lie N}

/-- The continuum part `b⁻²G̊_R` on the fine links. -/
def FrG (b : ℕ) (X : Lie N) (R : ℝ) : ℝ → Link ℤ → Link ℤ → LieEnd N := fun t e e' =>
  ((b : ℝ) ^ 2)⁻¹ • extZero (Gcirc X t R e.2 e'.2) ((fineLinkSites b).pos e - (fineLinkSites b).pos e')

/-- The residual. -/
def FfG (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (b : ℕ) (X : Lie N) (R : ℝ) : TKer N (Link ℤ) (Link ℤ) :=
  (G (b * R)).fluxScale b - TKer.ofFrame X (fineLinkSites b) (fineLinkSites b) (FrG b X R)

theorem smM_FrG (b : ℕ) (X : Lie N) (R : ℝ) (e e' : Link ℤ) : Lib.Taylor.SmM (fun t => FrG b X R t e e') := by
  by_cases hd : (fineLinkSites b).pos e - (fineLinkSites b).pos e' = 0
  · simp only [FrG, hd, extZero_eq]
    exact Lib.Taylor.SmM.const _
  · simp only [FrG, extZero_ne _ hd]
    exact Lib.Taylor.SmM.smul contDiff_const (smM_Gcirc X R _ _ _)

theorem commute_FrG (b : ℕ) (X : Lie N) (R t : ℝ) (e e' : Link ℤ) : Commute (FrG b X R t e e') (adMat X) := by
  by_cases hd : (fineLinkSites b).pos e - (fineLinkSites b).pos e' = 0
  · simp only [FrG, hd, extZero_eq, smul_zero]
    exact Commute.zero_left _
  · simp only [FrG, extZero_ne _ hd]
    exact (commute_Gcirc X t R _ _ _).smul_left _

theorem FrG_shift (hb : 1 ≤ b) (X : Lie N) (R t : ℝ) (u : Pt ℤ) (e e' : Link ℤ) :
    FrG b X R t ((fineLinkSites b).shift u e) ((fineLinkSites b).shift u e') = FrG b X R t e e' := by
  simp only [FrG]
  rw [shiftPos_fineLink hb u e, shiftPos_fineLink hb u e', add_sub_add_right_eq_sub]
  rfl

variable {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}

theorem comm_FfG (hGS : IsFundSol W0 X G S) (hb : 1 ≤ b) {R : ℝ} (hR : 2 ≤ R) :
    (FfG G b X R).CommMagnetic X (fineLinkSites b) (fineLinkSites b) ∧ (FfG G b X R).CommColourX X := by
  have hbR := two_le_bR hb hR
  refine ⟨Lib.Torus.commMagnetic_sub (Lib.Resolvent.commMagnetic_fine hb (Lib.Resolvent.isFine_link b) (Lib.Resolvent.isFine_link b) (fs_magG hGS hbR))
    (Lib.Torus.commMagnetic_ofFrame (shiftPos_fineLink hb) (shiftPos_fineLink hb) (smM_FrG b X R)
      (commute_FrG b X R) (fun t u e e' => FrG_shift hb X R t u e e')),
    Lib.Misc.commColourX_sub (Lib.Resolvent.commColourX_fluxScale (Lib.SUChart.commColourX_of_commCentraliser (fs_centG hGS hbR)) b)
      (Lib.Torus.commColourX_ofFrame _ _ (smM_FrG b X R) (commute_FrG b X R))⟩

theorem tcM_frame_FfG (R : ℝ) (j : Fin 3) (e e' : Link ℤ) :
    Lib.Taylor.tcM_Scaling j (fun t => (FfG G b X R).frame X (fineLinkSites b) (fineLinkSites b) t e e') =
      Lib.Gaussian.cb b ^ (j : ℕ) • Lib.Taylor.tcM_Scaling j (fun t => (G (b * R)).frame X linkSites linkSites t e e') -
                           Lib.Taylor.tcM_Scaling j (fun t => FrG b X R t e e') := by
  have hj : (j : ℕ) ≤ 2 := by omega
  simp only [FfG, Lib.Gaussian.frame_sub]
  rw [Lib.Taylor.tcM_sub (Lib.Taylor.smM_frame _ _ _ _ _ _) (Lib.Taylor.smM_frame _ _ _ _ _ _) hj, Lib.Resolvent.tcM_frame_fine (Lib.Resolvent.isFine_link b) (Lib.Resolvent.isFine_link b),
    Lib.Taylor.tcM_frame_ofFrame _ _ _ _ _ _ (smM_FrG b X R e e') j]

theorem tc_frame_FfG (R : ℝ) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) :
    taylorCoeff j (fun t => (FfG G b X R).frame X (fineLinkSites b) (fineLinkSites b) t e e' α β) =
      Lib.Gaussian.cb b ^ (j : ℕ) * taylorCoeff j (fun t => (G (b * R)).frame X linkSites linkSites t e e' α β) -
        Lib.Taylor.tcM_Scaling j (fun t => FrG b X R t e e') α β := by
  have h := congrArg (fun M : LieEnd N => M α β) (tcM_frame_FfG (G := G) (b := b) (X := X) R j e e')
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

theorem tc_FrG_ne (R : ℝ) (j : ℕ) (e e' : Link ℤ) (α β : LieIdx N)
    (hy : (fineLinkSites b).pos e - (fineLinkSites b).pos e' ≠ 0) :
    Lib.Taylor.tcM_Scaling j (fun t => FrG b X R t e e') α β = Lib.Gaussian.cb b * taylorCoeff j (fun t =>
      Gcirc X t R e.2 e'.2 ((fineLinkSites b).pos e - (fineLinkSites b).pos e') α β) := by
  simp only [Lib.Taylor.tcM_Scaling, FrG, extZero_ne _ hy, Matrix.smul_apply, smul_eq_mul]
  exact Lib.Taylor.taylorCoeff_const_mul _ _ _

/-- The scaling of `G̊` in coefficients: `b^{-2j}[t^j]G̊_{bR}(by) = b⁻²[t^j]G̊_R(y)`. -/
theorem tc_Gcirc_scale (hb : 1 ≤ b) (X : Lie N) (R : ℝ) (j : ℕ) (i i' : Dir) (y : Dir → ℝ) (α β : LieIdx N) :
    Lib.Gaussian.cb b ^ j * taylorCoeff j (fun t => Gcirc X t (b * R) i i' ((b : ℝ) • y) α β) =
      Lib.Gaussian.cb b * taylorCoeff j (fun t => Gcirc X t R i i' y α β) := by
  rw [← Lib.Taylor.taylorCoeff_comp_mul (Lib.Gaussian.cb b) (fun t => Gcirc X t (b * R) i i' ((b : ℝ) • y) α β)]
  have e : (fun t => Gcirc X (Lib.Gaussian.cb b * t) (b * R) i i' ((b : ℝ) • y) α β) =
      fun t => Lib.Gaussian.cb b * Gcirc X t R i i' y α β := by
    funext t
    have h := Gcirc_scale hb X t R i i' y
    rw [Lib.Gaussian.Gcirc_fineX] at h
    rw [h, Matrix.smul_apply, smul_eq_mul]
  rw [e, Lib.Taylor.taylorCoeff_const_mul]

theorem long_FfG (hGS : IsFundSol W0 X G S) (hb : 1 ≤ b)
    (FG : Fin 3 → Dir → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hFG : ∀ (j : Fin 3) R, 2 ≤ R → ∀ (e e' : Link ℤ) α β, 1 ≤ enorm4 (midpt e - midpt e') →
      taylorCoeff j (fun t => ((G R).frame X linkSites linkSites t e e' -
        Gcirc X t R e.2 e'.2 (midpt e - midpt e')) α β) = FG j e.2 e'.2 α β (midpt e - midpt e'))
    {R : ℝ} (hR : 2 ≤ R) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N)
    (h1 : 1 ≤ enorm4 ((fineLinkSites b).pos e - (fineLinkSites b).pos e')) :
    taylorCoeff j (fun t => (FfG G b X R).frame X (fineLinkSites b) (fineLinkSites b) t e e' α β) =
      Lib.Gaussian.cb b ^ (j : ℕ) * FG j e.2 e'.2 α β ((b : ℝ) • ((fineLinkSites b).pos e - (fineLinkSites b).pos e')) := by
  have _ := hGS
  have hj : (j : ℕ) ≤ 2 := by omega
  set y := (fineLinkSites b).pos e - (fineLinkSites b).pos e' with hydef
  have hm : midpt e - midpt e' = (b : ℝ) • y := fine_diff' b hb _ _
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hy0 : y ≠ 0 := fun h => by rw [h] at h1; simp [enorm4, esq] at h1; linarith
  have hmy : 1 ≤ enorm4 (midpt e - midpt e') := by
    rw [hm, Lib.Misc.enorm4_smul (by linarith)]
    nlinarith [Lib.Misc.enorm4_nonneg y]
  have hbR := two_le_bR hb hR
  have hF := hFG j (b * R) hbR e e' α β hmy
  rw [tc_sub_apply (Lib.Taylor.smM_frame X linkSites linkSites (G (b * R)) e e') (smM_Gcirc X (b * R) e.2 e'.2 _) hj]
    at hF
  rw [tc_frame_FfG, tc_FrG_ne R j e e' α β hy0, ← hm]
  have hs := tc_Gcirc_scale hb X R j e.2 e'.2 y α β
  rw [← hm] at hs
  rw [← hs, ← hF]
  ring

theorem affLog_FfG (hGS : IsFundSol W0 X G S) (hb : 1 ≤ b) (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N) :
    Lib.SUChart.AffLog (fun R => taylorCoeff j (fun t => (FfG G b X R).frame X (fineLinkSites b) (fineLinkSites b) t e e' α β)) := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hG : Lib.SUChart.AffLog (fun R => taylorCoeff j (fun t => (G R).frame X linkSites linkSites t e e' α β)) := by
    obtain ⟨-, -, h3⟩ := hGS
    exact Lib.SUChart.affLog_of_deriv fun R hR => (h3 R hR j).1 e e' α β
  have hFr : Lib.SUChart.AffLog (fun R => Lib.Taylor.tcM_Scaling j (fun t => FrG b X R t e e') α β) := by
    by_cases hd : (fineLinkSites b).pos e - (fineLinkSites b).pos e' = 0
    · refine (Lib.SUChart.AffLog.const 0).congr fun R _ => ?_
      simp only [Lib.Taylor.tcM_Scaling, FrG, hd, extZero_eq, smul_zero, Matrix.zero_apply]
      simp [taylorCoeff]
    · refine affLog_tc_of_log (fun R => smM_FrG b X R e e') (fun R hR t => ?_) hj α β
      simp only [FrG, extZero_ne _ hd]
      rw [Gcirc_log X t (by linarith : (0 : ℝ) < R) _ _ hd]
      module
  refine ((hG.comp_mul hb1).const_mul (Lib.Gaussian.cb b ^ (j : ℕ))).sub hFr |>.congr fun R _ => ?_
  exact tc_frame_FfG R j e e' α β

/-- **`𝒢_f = 𝔰G̊_R𝔰* + O₀`.** -/
theorem isClassO_G (hGS : IsFundSol W0 X G S) (hb : 1 ≤ b) :
    IsClassO X (JSpace.fineL.sites b) (JSpace.fineL.sites b) (JSpace.fineL.typ b) (JSpace.fineL.typ b) 0
      (FfG G b X) := by
  obtain ⟨-, h2, -⟩ := id hGS
  choose FG FS FN hFG hFS hFN hR using h2
  have hFGl : ∀ (j : Fin 3) R, 2 ≤ R → ∀ (e e' : Link ℤ) α β, 1 ≤ enorm4 (midpt e - midpt e') →
      taylorCoeff j (fun t => ((G R).frame X linkSites linkSites t e e' -
        Gcirc X t R e.2 e'.2 (midpt e - midpt e')) α β) = FG j e.2 e'.2 α β (midpt e - midpt e') :=
    fun j R hR' e e' α β h => (hR j R hR').1 e e' α β h
  show IsClassO X (fineLinkSites b) (fineLinkSites b) (JSpace.fineL.typ b) (JSpace.fineL.typ b) 0 (FfG G b X)
  refine isClassO_assemble (fun R hR' => comm_FfG hGS hb hR')
    (fun j τ τ' α β y => Lib.Gaussian.cb b ^ (j : ℕ) * FG j (τ.2.2.getD 0) (τ'.2.2.getD 0) α β ((b : ℝ) • y))
    (fun j τ τ' α β => contDiff_scaled (hFG j _ _ α β).1 _ _)
    (fun q => (long_bound_family (a := 0) (a' := -4) (by norm_num) hb FG hFG q).imp
      fun K hK j τ τ' α β y hy R hR' C hC => hK j _ _ α β y hy R hR' C hC)
    (fun R hR' j e e' α β h => long_FfG hGS hb FG hFGl hR' j e e' α β h)
    (short_bound_generic (shiftPos_fineLink hb) (shiftPos_fineLink hb) (fun R hR' => comm_FfG hGS hb hR') (repLL b)
      (repLL_finite b) (rep_LL hb) (affLog_FfG hGS hb))

end G

end YMFlow.M3.Proofs.Scaling
