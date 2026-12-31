module

public import SigmaModel.Proofs.Exp.FarResidual.Envelope
public import SigmaModel.Statements.Obs.Scalar
public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Proofs.Exp.FarResidual.PredictorBudget
import SigmaModel.Proofs.Exp.FarResidual.ScaleBounds
import SigmaModel.Proofs.Exp.CentreMean.Proof
import SigmaModel.Proofs.Exp.CentreMean.Kernels
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Proofs.Obs.Window.Bounds
import SigmaModel.Proofs.Exp.Precision.Precision

/-!
# FarResidual (L1345–L1350, L1378–L1395)

Choose a common row budget and window precision bound at fixed block scale.
The exponential truncation and covariance errors enter the linear residual comparison.
-/

public section

namespace SigmaModel

open FarResidual ExpCentreMean

theorem FarResidual.proof_of (hPrediction : Prediction.Stmt) (hLarge : LargeStep.Stmt) :
    FarResidual.Stmt := by
  intro n Cl hn hCl
  obtain ⟨aPred,BPred,Lpred,haPred,hBPred,hPred⟩ := hPrediction Cl.A Cl.F
  obtain ⟨_,Lprec,Pprec,hPrec⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨Pscale,hScale⟩ := hLarge n 2 Cl hn
  obtain ⟨Kdist,hKdist,hdist⟩ := TorusSiteDist.proof
  refine ⟨2, max (max Lpred Lprec) 2, max Pprec Pscale, fun L hL σ a => ?_⟩
  have hLpred : Lpred ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLprec : Lprec ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL₂ : 2 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨W₀,hW₀,hPrec⟩ := hPrec L hLprec σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,hPrec⟩ := hPrec W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨Kp,hKp,hPrec⟩ := hPrec Kc hKc
  have hKpp : 0 < Kp := by linarith
  obtain ⟨aW,cW,CW,r₀,haW,hcW,hCW,hWindow⟩ :=
    WindowBounds.proof Kp⁻¹ Kp Kp⁻¹ Kdist (by positivity) hKpp (by positivity) hKdist
  let Hbudget : ℝ := 5 + 4 * (1 + Cl.B)
  let J : ℝ := max 1 (max Hbudget (max BPred (max CW (Real.exp (2 * Cl.c) * Cl.B))))
  have hJ : 1 ≤ J := le_max_left _ _
  have hHbudget : 1 ≤ Hbudget := by dsimp [Hbudget]; linarith [hCl.B_pos]
  have hHJ : Hbudget ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hPJ : BPred ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCJ : CW ≤ J :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hEJ : Real.exp (2 * Cl.c) * Cl.B ≤ J :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  let Ktail : ℝ := max 1 (max (2000000 * (5 * (L : ℝ)) / Cl.c) (200000 / cW))
  let K : ℝ := max Ktail (residualConstant J)
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKpos : 0 < K := by linarith
  let Klarge : ℝ := max 32 (max (1000 * (5 * (L : ℝ) + 2))
    (max 2000000 (100000 * (max r₀ 0 + 1))))
  have hKlarge' : 32 ≤ Klarge := le_max_left _ _
  have hKlarge : 1 ≤ Klarge := by linarith
  refine ⟨K,hK,fun P hP => ?_⟩
  obtain ⟨H₀,hPrec⟩ := hPrec P ((le_max_left _ _).trans hP)
  obtain ⟨H₁,hScale⟩ := hScale P ((le_max_right _ _).trans hP) L hL₂ Klarge hKlarge
  refine ⟨max H₀ H₁,fun H hH k hk X₀ hdata => ?_⟩
  have hprec := hPrec H ((le_max_left _ _).trans hH) k hk X₀ hdata
  have hscale := hScale H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hdata
  intro 𝕜 _ G G' _ _ X r δ κ hX hR
  subst X₀
  obtain ⟨ε₀,κ₀,C₀,hgeom,hO,_⟩ := hdata.kernels
  have hc₀ : X.S.c₀ = Cl.c₀ := by rw [hgeom]; rfl
  have hc₀p : 0 ≤ X.S.c₀ := by rw [hc₀]; linarith [hCl.d_pos,hCl.d_lt]
  have hc₀' : X.S.c₀ ≤ 1 := hc₀.symm ▸ hCl.c₀_lt.le
  have hs : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hdata.side with he | he <;> rw [he] <;> push_cast <;>
      linarith [Nat.cast_nonneg (α := ℝ) L]
  have hs' : Lpred ≤ X.g.side := by
    rcases hdata.side with he | he <;> rw [he] <;> omega
  have hMlarge : Klarge ≤ X.M := hscale.range.1
  have hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M :=
    (by linarith : 1000 * ((X.g.side : ℝ) + 2) ≤ 1000 * (5 * (L : ℝ) + 2)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans hMlarge))
  have hMtail : (2000000 : ℝ) ≤ X.M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMlarge))
  have hMwin : 100000 * (max r₀ 0 + 1) ≤ X.M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMlarge))
  have hR₀ : r₀ ≤ X.range := window_threshold X.toStepData hMwin
  obtain ⟨hu',hwsmall⟩ := small_step X.toStepData hKlarge' hscale
  let ε := Real.exp (-Cl.c * ((cutRange X.M : ℝ) / X.g.side - 2)) * Cl.B
  let η := CW * Real.exp (-cW * (X.range : ℝ))
  have hε : 0 ≤ ε := mul_nonneg (Real.exp_pos _).le hCl.B_pos.le
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hKtail₁ : 2000000 * (X.g.side : ℝ) / Cl.c ≤ K := by
    calc
      _ ≤ 2000000 * (5 * (L : ℝ)) / Cl.c := by gcongr; exact hCl.c_pos.le
      _ ≤ Ktail := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ K := le_max_left _ _
  have hKtail₂ : 200000 / cW ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hε' : ε ≤ J * Real.exp (-(X.M : ℝ) / K) :=
    (cut_tail_le X.toStepData hCl.c_pos hCl.B_pos.le hO.grid.lawful.side_pos hKpos hKtail₁
      hMtail).trans (mul_le_mul_of_nonneg_right hEJ (Real.exp_pos _).le)
  have hη' : η ≤ J * Real.exp (-(X.M : ℝ) / K) :=
    (window_tail_le X.toStepData hcW hCW.le hKpos hKtail₂ (by linarith)).trans
      (mul_le_mul_of_nonneg_right hCJ (Real.exp_pos _).le)
  have hfull : FullKernelFacts X.T X.T' (X.O.fold X.T X.T') X.S.c₀ := by
    rw [hc₀]
    exact full_kernel_facts X.T X.T' hCl hO hR.coarse
  obtain ⟨hr,hr',hM'⟩ := step_cut_budgets X.T X.T' hO.grid.lawful hCl.c_pos hCl.B_pos.le
    (Nat.cast_nonneg (cutRange X.M)) hO.bounded
  have hp := (hPred X.g hO.grid hs' κ₀ C₀ hO.form hO.cov).1 [] (by simp)
  have hpred : RowBudget X.ker.pred BPred := by
    apply pred_row_budget X haPred.le
    rw [hO.step.2.1]
    simpa [latticeDiff] using hp
  have hbudget := kernelBudgets X hCl hO hc₀ hR.coarse
  classical
  have hp' := hprec G G' X.T X.T' hR.coarse
  intro s o hB hgood hfar
  dsimp only
  intro h hh
  obtain ⟨hCov,hDef⟩ := ((hWindow G X.prec X.T.dist X.range (hdist G X.T) hR₀ hp'
    (X.free s.B s.m)).1 0 le_rfl)
  have hC := absBudget_of_weighted (by positivity : 0 ≤ 2 * aW)
    (hdist G X.T).nonneg hCov
  have hD := absBudget_of_weighted (by positivity : 0 ≤ 2 * aW)
    (hdist G X.T).nonneg hDef
  simp only [add_zero, div_one] at hC hD
  have hHCl : Cl.B ≤ Hbudget := by dsimp [Hbudget]; linarith [hCl.B_pos]
  have hj := pointwise_residual X s hO.grid hR.coarse hO.step.2.2.1 o hM hB hgood
    hfar hc₀p hc₀' (hscale.ratioU.1.trans_le hscale.ratioU.2.1) hwsmall
    hHbudget hBPred.le hCW.le hε hη hfull (hr.weaken hHCl) (hr'.weaken hHCl)
    (hM'.weaken hHCl) hpred hbudget
    (fun x => sum_abs_le _ _ (absBudget_row hC x))
    (fun x => sum_abs_le _ _ (absBudget_col hD x)) h hh
  have hZ : 1 + (X.M : ℝ) ≤ X.big := by
    unfold StepData.big
    linarith [hscale.one_le_p]
  have he := residualEnvelope_le X.toStepData (t := Real.exp (-(X.M : ℝ) / K))
    hJ (zero_le_one.trans hHbudget) hHJ
    hBPred.le hPJ hCW.le hCJ hε hη (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) hKpos.le))
    hε' hη' hscale.ratioU.1.le hu' (hscale.ratioU.1.trans_le hscale.ratioU.2.1).le
    hscale.ratioU.2.2 hZ hscale.normal.big
  have hbound := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right Ktail (residualConstant J)) (sq_nonneg X.big))
    (by positivity : 0 ≤ X.u ^ 2 + Real.exp (-(X.M : ℝ) / K)))
  exact ⟨hj.1, fun m hm A hA => (hj.2 m hm A hA).trans hbound⟩

end SigmaModel
