module

public import SigmaModel.Proofs.Exp.FreeGaussian.Change
public import SigmaModel.Proofs.Exp.FreeGaussian.Domain
public import SigmaModel.Proofs.Exp.FreeGaussian.Correction
public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Proofs.Exp.Precision.Precision
import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain
import SigmaModel.Proofs.Obs.Window.LogDet
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Statements.Exp.AssemblyWeights

/-! # FreeGaussianIntegral (L1421–L1425, L1457–L1463, L1499). -/

public section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel

private theorem freeGaussianIntegral (hWindow : RestrictedWindowDomain.Stmt)
    (hMatrix : RestrictedMatrixWalkDomain.Stmt) (hLarge : LargeStep.Stmt) :
    FreeGaussianIntegral.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨_, Lp, Pp, hp⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨_, Lw, Pw, hw⟩ := hWindow n Cl hn hCl
  obtain ⟨m, Lm, Pm, hm⟩ := hMatrix n Cl hn hCl
  obtain ⟨Ps, hs⟩ := hLarge n 0 Cl hn
  obtain ⟨D, hd, hdist⟩ := TorusSiteDist.proof
  refine ⟨m, max 2 (max Lp (max Lw Lm)), max Ps (max Pp (max Pw Pm)), ?_⟩
  intro L hL σ a
  obtain ⟨Wp, hWp, hp⟩ := hp L (by omega) σ a
  obtain ⟨Ww, hWw, hw⟩ := hw L (by omega) σ a
  obtain ⟨Wm, hWm, hm⟩ := hm L (by omega) σ a
  refine ⟨max Wp (max Ww Wm), by linarith [le_max_left Wp (max Ww Wm)], ?_⟩
  intro W hW
  obtain ⟨Cp, hCp, hp⟩ := hp W (le_trans (le_max_left _ _) hW)
  obtain ⟨Cw, hCw, hw⟩ := hw W ((le_max_left _ _).trans ((le_max_right _ _).trans hW))
  obtain ⟨Cm, hCm, hm⟩ := hm W ((le_max_right _ _).trans ((le_max_right _ _).trans hW))
  refine ⟨max Cp (max Cw Cm), by linarith [le_max_left Cp (max Cw Cm)], ?_⟩
  intro Kc hKc
  obtain ⟨Jp, hJp, hp⟩ := hp Kc (le_trans (le_max_left _ _) hKc)
  obtain ⟨Jw, hJw, hw⟩ := hw Kc ((le_max_left _ _).trans ((le_max_right _ _).trans hKc))
  obtain ⟨Jm, hJm, hm⟩ := hm Kc ((le_max_right _ _).trans ((le_max_right _ _).trans hKc))
  have hjp : 0 < Jp := by linarith
  obtain ⟨c, r₀, hc, hlog⟩ := WindowLogDet.proof Jp⁻¹ Jp Jp⁻¹ D
    (inv_pos.mpr hjp) hjp (inv_pos.mpr hjp) hd
  let Q := max 1 (max (100 * (5 * (L : ℝ) + 2)) (100000 * (max 1 r₀ + 1)))
  refine ⟨max Jw Jm, hJw.trans (le_max_left _ _), ?_⟩
  intro P hP
  obtain ⟨Hp, hp⟩ := hp P ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨Hw, hw⟩ := hw P ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hP)))
  obtain ⟨Hm, hm⟩ := hm P ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hP)))
  obtain ⟨Hs, hs⟩ := hs P ((le_max_left _ _).trans hP) L (by omega) Q (le_max_left _ _)
  refine ⟨max Hs (max Hp (max Hw Hm)), ?_⟩
  intro H hH k hk X₀ hX₀ 𝕜 _ G G' _ _ X r δ κ hX hR _ _ marks V Φ
    B f pullback gaussian hΦ hbound ht hcap
  have hlarge := hs H ((le_max_left _ _).trans hH) σ a W Kc k hk X₀ hX₀
  have hprec := hp H ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) k hk X₀ hX₀
  have hwindow := hw H ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hH))) k hk X₀ hX₀
    𝕜 G G' X r δ κ hX (hR.mono (le_max_left _ _))
  have hmatrix := hm H ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hH))) k hk X₀ hX₀
    𝕜 G G' X r δ κ hX (hR.mono (le_max_right _ _))
  subst X₀
  obtain ⟨_, _, _, _, hker, _⟩ := hX₀.kernels
  have hg := hker.grid.lawful
  have hside : (X.g.side : ℝ) ≤ 5 * (L : ℝ) := by
    have hs : X.g.side ≤ 5 * L := by rcases hX₀.side with hs | hs <;> omega
    exact_mod_cast hs
  have hM : 100 * ((X.g.side : ℝ) + 2) ≤ X.M := by
    have hQ : 100 * (5 * (L : ℝ) + 2) ≤ Q :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith [hlarge.range.1]
  have hrange : r₀ ≤ X.range := by
    have hQ : 100000 * (max 1 r₀ + 1) ≤ Q :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hdiv : X.M ≤ X.range * 100000 + 100000 := by
      unfold StepData.range
      have := Nat.mod_add_div X.M 100000
      have := Nat.mod_lt X.M (by decide : 0 < 100000)
      omega
    have hd' : (X.M : ℝ) ≤ (X.range : ℝ) * 100000 + 100000 := by exact_mod_cast hdiv
    linarith [hlarge.range.1, le_max_right 1 r₀]
  let s : StepState n G G' := ⟨B, marks, V, X.parent V⟩
  have hgood : X.IsGood s (wide X.g X.T' X.M 1 B) := by
    intro e he hmark
    have hsub : e ∈ X.T'.bondsIn B := by
      dsimp [B]
      simp [Periods.bondsIn]
    have hle := le_of_not_gt (fun hh => hmark ((ht e hsub).mpr hh))
    have hu := hlarge.ratioU.1.trans_le hlarge.ratioU.2.1
    linarith
  have hsub : wide X.g X.T' X.M 1 B ⊆ s.B := Finset.subset_univ _
  obtain ⟨he, hC, hA, _, _, hu⟩ := hwindow s B
  obtain ⟨hsmall, hsum, hzero, _, _, _, hpos⟩ := hmatrix s B hsub hgood
  have hdom := FreeGaussian.full_contraction X s Jm Jw
    (Jm * X.big ^ m * X.u ^ 2) (Jm * Real.exp (-(X.M : ℝ) / Jm))
    (Jw * Real.exp (-(X.M : ℝ) / Jw)) hJm hJw (by positivity)
    (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith [hlarge.normal.big]) _))
      (sq_nonneg _)) (by positivity) he (hdist G X.T).nonneg hsmall hg hR.coarse hC hA
    (by simpa only [add_zero, div_one] using (hu 0 le_rfl).2.2)
    ⟨hsum, hzero, fun j hj i => (hpos j hj).2.2.1 i⟩
  obtain ⟨hC', hA', hcA, hcH⟩ := hdom
  have hgram := FreeGaussian.selected_gram X marks hg hR.coarse hker.step.2.2.1 hM
  have hD : ((X.matD B marks)ᵀ * X.matD B marks).PosDef := hgram.symm ▸ hA'
  have hcorrect := fun q => FreeGaussian.correction X marks V q hg hR.coarse hgram hC' hD
    (hgram.symm ▸ hcA) hcH
    (hlog G X.prec X.T.dist X.range (hdist G X.T) hrange
      (hprec G G' X.T X.T' hR.coarse) (X.free B marks)).2.2.2
  dsimp only [pullback, gaussian, f]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun η => FreeGaussian.pointwise_integral X B marks V η
    (by omega) (by linarith [hlarge.normal.strength]) Φ hΦ hbound hcap hC' hD hcorrect

theorem FreeGaussianIntegral.proof_of (hMatrix : RestrictedMatrixWalkDomain.Stmt)
    (hLarge : LargeStep.Stmt) : FreeGaussianIntegral.Stmt :=
  freeGaussianIntegral RestrictedWindowDomain.proof hMatrix hLarge

end SigmaModel
