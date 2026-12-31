module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Obs.Window.Bounds
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Exp.TransferSmooth.Positive
public import SigmaModel.Proofs.Exp.TransferSmooth.StepCore

/-! # `DensityTransferSmooth` (L1487–L1491, L1507–L1514)

Use positive Gaussian window covariances, the principal graph-chart change of variables
on held spins and the fixed-coordinate motion on all other spins.
-/

public section

namespace SigmaModel

open TransferSmooth

private theorem range_lower {M : ℕ} {r₀ : ℝ}
    (hM : 100000 * (r₀ + 1) ≤ (M : ℝ)) : r₀ ≤ (M / 10 ^ 5 : ℕ) := by
  have he := Nat.div_add_mod M (10 ^ 5)
  have hmod := Nat.mod_lt M (by norm_num : 0 < (10 : ℕ) ^ 5)
  have he' := congrArg (fun x : ℕ => (x : ℝ)) he
  push_cast at he'
  have hm' : (M % 100000 : ℕ) < 100000 := by simpa using hmod
  have hreal : ((M % 100000 : ℕ) : ℝ) < (100000 : ℝ) := by exact_mod_cast hm'
  norm_num at he' ⊢
  linarith only [he', hM, hreal]

open Classical in
theorem DensityTransferSmooth.proof_of (hScales : LargeScales.Stmt) :
    DensityTransferSmooth.Stmt := by
  intro n Cl hn hCl
  obtain ⟨D, hD, hdist⟩ := TorusSiteDist.proof
  obtain ⟨m, L₀, P₀, hPrec⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨P₁, hS⟩ := hScales 0
  refine ⟨m, max 2 L₀, max P₀ P₁, fun L hL σ a => ?_⟩
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  obtain ⟨W₀, hW₀, hPrec⟩ := hPrec L ((le_max_right _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hPrec⟩ := hPrec W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hPrec⟩ := hPrec Kc hKc
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨aW, cW, CW, r₀, haW, hcW, hCW, hWindow⟩ :=
    WindowBounds.proof K⁻¹ K K⁻¹ D (inv_pos.mpr hKpos) hKpos (inv_pos.mpr hKpos) hD
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨HP, hPrec⟩ := hPrec P ((le_max_left _ _).trans hP)
  obtain ⟨D₀, hS⟩ := hS P ((le_max_right _ _).trans hP)
  let Kscale := max 2 (max (24 * Kc) (100000 * (r₀ + 1)))
  have hKs : 1 ≤ Kscale := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  obtain ⟨HS, hS⟩ := hS D₀ le_rfl n L hn hL₂ Kscale hKs
  refine ⟨max HP HS, fun H hH k hk X₀ hX₀ => ?_⟩
  have hScale := hS H ((le_max_right _ _).trans hH)
  have hprec := hPrec H ((le_max_left _ _).trans hH) k hk X₀ hX₀
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans hScale.base
  have hn₂ : 2 ≤ n := by omega
  have hnormal := hX₀.isNormal hn₂ (by omega : 1 ≤ L) hH₂
  have hM : Kscale ≤ (X₀.M : ℝ) := by
    rw [hX₀.scaleM.1, stepM]
    have hlog := hScale.log k
    have hlog₁ : 1 ≤ Real.log (stepH n L H k) := hKs.trans hlog
    have hsq : Real.log (stepH n L H k) ≤ Real.log (stepH n L H k) ^ 2 := by
      nlinarith
    exact hlog.trans (hsq.trans (Nat.le_ceil _))
  have hrange : r₀ ≤ (X₀.range : ℝ) :=
    range_lower ((le_max_right (24 * Kc) _).trans ((le_max_right 2 _).trans hM))
  have hu (k' : ℕ) : 0 < stepU n L H P k' := by
    have hγ : 0 ≤ stiffGamma n L := by
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
      unfold stiffGamma
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hnR) (Real.log_nonneg hLR)) (by positivity)
    have hH' : 0 < stepH n L H k' := by
      unfold stepH
      have := mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) k')
      linarith
    have hlog : 0 < Real.log (stepH n L H k') := zero_lt_one.trans_le (hKs.trans (hScale.log k'))
    unfold stepU stepP
    exact div_pos (Real.rpow_pos_of_pos hlog _) (Real.sqrt_pos.mpr hH')
  have hsmall : |3 * X₀.Kc * X₀.u| ≤ 1 / 8 := by
    have hKc₁ : 1 ≤ Kc := hK₀.trans hKc
    have hKu : 24 * Kc ≤ Kscale := (le_max_left _ _).trans (le_max_right _ _)
    have h := hScale.small k
    simp only [pow_zero, mul_one, ← hX₀.scaleU.1] at h
    have hu' : 0 < X₀.u := hX₀.scaleU.1.symm ▸ hu k
    rw [hX₀.scaleK, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right hKu hu'.le
    linarith
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg B μ η I₀ I Ψ V Good F Unit D'
    hI₀ hI hGood hdepV hMeas hdepq hcap hs hb
  subst X₀
  obtain ⟨ε, ζ, C, -, hg, -⟩ := hX₀.kernels
  have hA : IsWindowPrecision X.prec X.T.dist K⁻¹ K K⁻¹ X.range :=
    hprec G G' X.T X.T' hReg.coarse
  have hw := hWindow G X.prec X.T.dist X.range (hdist G X.T) hrange hA (X.free B μ)
  have hCov := matC_posDef X B μ hcW (fun f => (hw.2 f).1)
  have heps : 0 < X.eps := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hnormal.strength))
  have hu' : 0 < X.u' := hX₀.scaleU.2.symm ▸ hu (k - 1)
  obtain ⟨N, hN⟩ := hb
  exact stepCore X hg.grid hReg.coarse heps hu' hsmall B μ η hCov I₀ I Ψ V r Good
    (fun j A => good_near X B μ I V A hGood) hI₀ hI hdepV hMeas hdepq hcap hs
    (max 0 N) (le_max_left _ _) (fun V' hV q j hj A hA =>
      (hN V' hV q j hj A hA).trans (le_max_right _ _))

end SigmaModel
