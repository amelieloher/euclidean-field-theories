module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Exp.ResidualTerms.Numeric
public import SigmaModel.Proofs.Exp.ResidualTerms.Accuracy
import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
import SigmaModel.Proofs.Exp.Precision.Precision
import SigmaModel.Proofs.Exp.CentreMean.Proof
import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-!
# ResidualTerms (paper L1616–L1629)

The support coefficient estimates give an exponentially small site norm, uniformly
over the guarded states. LargeStep then converts it to any requested power of g
at a common lower threshold for the block scale.
-/

public section

namespace SigmaModel

open ResidualWalks

private theorem uniform_residual_tail (hMatrix : RestrictedMatrixWalkDomain.Stmt)
    (hScale : LargeStep.Stmt) (n : ℕ) (Cl : StepClass) (t : ℝ)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) (ht : 0 ≤ t) :
    ForDiskSteps n Cl fun m K r _ _ X =>
      X.KindLe r .res t (K * X.big ^ m * X.b * Real.exp (-(X.M : ℝ) / K)) := by
  classical
  obtain ⟨_, Lp, Pp, hp⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨_, Lw, Pw, hw⟩ := RestrictedWindowDomain.proof n Cl hn hCl
  obtain ⟨mm, Lm, Pm, hm⟩ := hMatrix n Cl hn hCl
  obtain ⟨mc, Lc, Pc, hmean⟩ := CentreMean.proof n Cl hn hCl
  let m := max mm mc
  obtain ⟨Ps, hs⟩ := hScale n (m + 60) Cl hn
  refine ⟨52, max 2 (max (max Lp Lw) (max Lm Lc)),
    max Ps (max (max Pp Pw) (max Pm Pc)), fun L hL σ a => ?_⟩
  obtain ⟨Wp, hWp, hp⟩ := hp L (by omega) σ a
  obtain ⟨Ww, _, hw⟩ := hw L (by omega) σ a
  obtain ⟨Wm, _, hm⟩ := hm L (by omega) σ a
  obtain ⟨Wc, _, hmean⟩ := hmean L (by omega) σ a
  let W₀ := max (max Wp Ww) (max Wm Wc)
  have hWp' : Wp ≤ W₀ := (le_max_left Wp Ww).trans (le_max_left _ _)
  have hWw' : Ww ≤ W₀ := (le_max_right Wp Ww).trans (le_max_left _ _)
  have hWm' : Wm ≤ W₀ := (le_max_left Wm Wc).trans (le_max_right _ _)
  have hWc' : Wc ≤ W₀ := (le_max_right Wm Wc).trans (le_max_right _ _)
  refine ⟨W₀, hWp.trans hWp', fun W hW => ?_⟩
  obtain ⟨Cp, hCp, hp⟩ := hp W (hWp'.trans hW)
  obtain ⟨Cw, _, hw⟩ := hw W (hWw'.trans hW)
  obtain ⟨Cm, _, hm⟩ := hm W (hWm'.trans hW)
  obtain ⟨Cc, _, hmean⟩ := hmean W (hWc'.trans hW)
  let C₀ := max (max Cp Cw) (max Cm Cc)
  have hCp' : Cp ≤ C₀ := (le_max_left Cp Cw).trans (le_max_left _ _)
  have hCw' : Cw ≤ C₀ := (le_max_right Cp Cw).trans (le_max_left _ _)
  have hCm' : Cm ≤ C₀ := (le_max_left Cm Cc).trans (le_max_right _ _)
  have hCc' : Cc ≤ C₀ := (le_max_right Cm Cc).trans (le_max_right _ _)
  refine ⟨C₀, hCp.trans hCp', fun Kc hKc => ?_⟩
  obtain ⟨Kp, hKp, hp⟩ := hp Kc (hCp'.trans hKc)
  obtain ⟨Kw, hKw, hw⟩ := hw Kc (hCw'.trans hKc)
  obtain ⟨Km, hKm, hm⟩ := hm Kc (hCm'.trans hKc)
  obtain ⟨Kmean, hKmean, hmean⟩ := hmean Kc (hCc'.trans hKc)
  let K := max (max Kp Kw) (max Km Kmean)
  have hKp' : Kp ≤ K := (le_max_left Kp Kw).trans (le_max_left _ _)
  have hKw' : Kw ≤ K := (le_max_right Kp Kw).trans (le_max_left _ _)
  have hKm' : Km ≤ K := (le_max_left Km Kmean).trans (le_max_right _ _)
  have hKmean' : Kmean ≤ K := (le_max_right Km Kmean).trans (le_max_right _ _)
  have hK : 1 ≤ K := hKp.trans hKp'
  let Q := residualScaleK t K L
  have hQ : 1 ≤ Q := by
    have hC : 0 ≤ matrixConstant t K := by unfold matrixConstant priceConstant; positivity
    unfold Q residualScaleK
    linarith [hK, hC, pow_nonneg hC 2, pow_nonneg hC 3, Nat.cast_nonneg (α := ℝ) L]
  let Kout := residualOutputK n t K
  have hKout : K ≤ Kout := le_max_left _ _
  refine ⟨Kout, hK.trans hKout, fun P hP => ?_⟩
  obtain ⟨Hp, hp⟩ := hp P ((le_max_left Pp Pw).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hP)))
  obtain ⟨Hw, hw⟩ := hw P ((le_max_right Pp Pw).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hP)))
  obtain ⟨Hm, hm⟩ := hm P ((le_max_left Pm Pc).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hP)))
  obtain ⟨Hc, hmean⟩ := hmean P ((le_max_right Pm Pc).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hP)))
  obtain ⟨Hs, hs⟩ := hs P ((le_max_left _ _).trans hP) L (by omega) Q hQ
  refine ⟨max Hs (max (max Hp Hw) (max Hm Hc)), fun H hH k hk X₀ hX₀ => ?_⟩
  have hp := hp H ((le_max_left Hp Hw).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hH))) k hk X₀ hX₀
  have hw := hw H ((le_max_right Hp Hw).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hH))) k hk X₀ hX₀
  have hm := hm H ((le_max_left Hm Hc).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hH))) k hk X₀ hX₀
  have hmean := hmean H ((le_max_right Hm Hc).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hH))) k hk X₀ hX₀
  have hs := hs H ((le_max_left _ _).trans hH) σ a W Kc k hk X₀ hX₀
  obtain ⟨_, _, _, _, hO, _⟩ := hX₀.kernels
  have hg := hO.grid.lawful
  have hside : X₀.g.side ≤ 5 * L := by rcases hX₀.side with h | h <;> omega
  intro 𝕜 _ G G' _ _ X r δ κ he hR
  subst X₀
  have hRwin := hR.mono (hKw'.trans hKout)
  have hRmat := hR.mono (hKm'.trans hKout)
  have hRmean := hR.mono (hKmean'.trans hKout)
  have hprec := hp G G' X.T X.T' hR.coarse
  obtain ⟨_, _, hd⟩ := TorusSiteDist.proof
  have hdist := hd G X.T
  have hbig := hs.normal.big
  have hkwPos : 0 < Kw := zero_lt_one.trans_le hKw
  have hExp : Kw * Real.exp (-(X.M : ℝ) / Kw) ≤ K * Real.exp (-(X.M : ℝ) / K) := by
    refine mul_le_mul hKw' (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hkwPos hKw'
  have hI : Inputs X m K := by
    refine ⟨hg, hprec.range, ?_, ?_, ?_, ?_, ?_⟩
    · intro s P
      obtain ⟨_, _, _, _, hA, _⟩ := hw 𝕜 G G' X r δ κ rfl hRwin s P
      obtain ⟨hr, hc⟩ := kernel_unweighted (inv_nonneg.mpr hkwPos.le)
        (fun (i j : X.freeIn s P) => hdist.nonneg i j) hA
      exact ⟨fun i => (hr i).trans hKw', fun j => (hc j).trans hKw'⟩
    · intro s P v hv
      obtain ⟨_, _, _, _, _, hcv⟩ := hw 𝕜 G G' X r δ κ rfl hRwin s P
      obtain ⟨_, hC, hU⟩ := hcv v hv
      obtain ⟨hrC, hcC⟩ := kernel_unweighted (inv_nonneg.mpr hkwPos.le)
        (fun (i j : X.freeIn s P) => hdist.nonneg i j) hC
      obtain ⟨hrU, hcU⟩ := kernel_unweighted (inv_nonneg.mpr hkwPos.le)
        (fun (i j : X.freeIn s P) => hdist.nonneg i j) hU
      have hden : 0 ≤ 1 + v := by linarith
      exact ⟨fun i => (hrC i).trans (div_le_div_of_nonneg_right hKw' hden),
        fun j => (hcC j).trans (div_le_div_of_nonneg_right hKw' hden),
        fun i => (hrU i).trans (div_le_div_of_nonneg_right hExp hden),
        fun j => (hcU j).trans (div_le_div_of_nonneg_right hExp hden)⟩
    · intro s P
      exact (hw 𝕜 G G' X r δ κ rfl hRwin s P).2.2.2.1
    · intro s P hr hg'
      obtain ⟨_, _, _, _, hJ, _, _⟩ := hm 𝕜 G G' X r δ κ rfl hRmat s P hr hg'
      intro i
      have hh := hJ i
      simp only [pow_zero, one_mul, Matrix.of_apply] at hh
      calc
        _ ≤ ∑ j : X.freeIn s P, (|X.walkA s P i j| * Real.exp (X.T.dist i j / Km)) *
            ‖(X.walkT s P i : Amb n) - X.walkT s P j‖ := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
            (div_nonneg (hdist.nonneg _ _) (zero_le_one.trans hKm)))
        _ ≤ Km * X.big ^ mm * X.u := hh
        _ ≤ K * X.big ^ m * X.u := by
          have hu := hs.ratioU.1.le
          apply mul_le_mul_of_nonneg_right _ hu
          exact mul_le_mul hKm' (pow_le_pow_right₀ hbig (le_max_left _ _))
            (by positivity) (by linarith)
    · intro s o hsub hgood x hx hx'
      obtain ⟨_, hh⟩ := hmean 𝕜 G G' X r δ κ rfl hRmean s o
      have hjet := hh hsub hgood x hx hx'
      refine ⟨hjet.1, fun j hj A hA => (hjet.2 j hj A hA).trans ?_⟩
      apply mul_le_mul_of_nonneg_right _ hs.ratioU.1.le
      exact mul_le_mul hKmean' (pow_le_pow_right₀ hbig (le_max_right _ _))
        (by positivity) (by linarith)
  obtain ⟨hM, hu, hμ, hμ₀, he, hres, hsmall⟩ :=
    scale_sufficient X.toStepData m L t K ht hK hside hs
  have h := state_kindLe m K hI hR.coarse t ht hK hbig
    (zero_le_one.trans hs.one_le_p) hs.ratioU.1 hs.ratioU.2.1 hs.ratioU.2.2
    hu hμ hμ₀ hM (by exact_mod_cast hQ.trans hs.range.2) (by exact_mod_cast hs.ratioM)
    hs.normal.strength (by linarith : residualPrice X.toStepData t ^ 2 * K *
      Real.exp (-(X.M : ℝ) / K) < 1) hres hsmall r hR.order
  exact h.mono (siteBudget_tail_le X hn t K ht hK hs.normal.strength hbig
    (zero_le_one.trans hs.one_le_p) he)

/-- The residual terms have arbitrary order, at the common lower block-scale threshold. -/
theorem ResidualTerms.proof_of (hMatrix : RestrictedMatrixWalkDomain.Stmt)
    (hScale : LargeStep.Stmt) : ResidualTerms.Stmt := by
  intro n Cl t hn hCl ht
  exact accuracy_of_tail hScale hn (uniform_residual_tail hMatrix hScale n Cl t hn hCl ht)

end SigmaModel

