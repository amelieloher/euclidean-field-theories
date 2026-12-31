module

public import SigmaModel.Proofs.Spin.Contraction.UniformReady
public import SigmaModel.Proofs.Spin.Contraction.RealizedContinuation
public import SigmaModel.Proofs.Spin.Contraction.HarmonicRowDerivative
public import SigmaModel.Proofs.Spin.Contraction.ContractionBounds
public import SigmaModel.Proofs.Spin.Contraction.FinalArithmetic
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-!
# SpinCentredContraction
L3420–L3427, proof L3439–L3470. The derivative of the lifted normalized
law is estimated with its translated chart moments, and the harmonic
component is removed using the wider output continuation.
-/

public section

namespace SigmaModel

open Bg MeasureTheory SpinContraction
open scoped ENNReal Topology

/-- Contraction of the full and longitudinal centered seminorms. -/
theorem SpinCentredContraction.proof_of (hPred : Prediction.Stmt)
    (hIso : Isometry.Stmt) : SpinCentredContraction.Stmt := by
  classical
  intro n hn φ hφ A Fc c C hc hC
  obtain ⟨B, L₀, hB, hL₀, hside, hready⟩ :=
    uniform_ready_points hPred Covariance.proof hIso n hn φ hφ A Fc c C hc
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL
  obtain ⟨J, T, H, Cv, hJ, hT, hH, hCv, hreadyL⟩ := hready L hL
  refine ⟨J, hJ, ?_⟩
  intro σpoly C_L A₀ d hCL hA₀ l K hl hK
  have hn' : 2 ≤ n := by omega
  obtain ⟨Cs, bsrc, k, hCs, hbsrc, hsource⟩ := uniform_source_bounds n l hn hl J hJ
  obtain ⟨Ch, hCh, hHarm, hHd⟩ := harmonic_bounds n l hn'
  obtain ⟨Bg, bG, hBg, hbG, hGbound⟩ := spinLinear_weighted_derivative n l hn hl c C hc hC
  let Ctest := max Cs Ch
  have hCt : 0 < Ctest := hCs.trans_le (le_max_left _ _)
  let Csite := Cs * 2 ^ k
  have hCsite : 0 < Csite := by dsimp only [Csite]; positivity
  let Mmax := 2 * B / L + 1
  have hMmax : 0 ≤ Mmax := by dsimp only [Mmax]; positivity
  let Cd := PredictionPoint.derivativeConstant n l Ctest Mmax (2 * B + 1) T
  have hCd : 0 ≤ Cd := PredictionPoint.derivativeConstant_nonneg n l hCt.le hMmax
    (by positivity) hT.le
  let Ca := Ctest * 2 ^ 11 + Ctest ^ 2 * (T + 1) * 2 ^ 7
  let Ca₀ := Ctest * 2 ^ 7
  have hCa : 0 ≤ Ca := by dsimp only [Ca]; positivity
  have hCa₀ : 0 ≤ Ca₀ := by dsimp only [Ca₀]; positivity
  let Cr := 2 * Bg * Ca₀
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  let Cbig := 1 + Cv + Cd + Cr + Ca
  have hCb : 0 < Cbig := by dsimp only [Cbig]; positivity
  obtain ⟨br, hbr, hR⟩ := hreadyL σpoly C_L A₀ d hCL hA₀ K (H * Csite) k hK
    (mul_nonneg hH hCsite.le)
  obtain ⟨ba, hba, harith⟩ := contraction_arithmetic_for_side B hB.le L
    (hside.trans (by exact_mod_cast hL)) Cbig 38 hCb.le
  let b₀ := max (max bsrc br) (max bG ba)
  have hb₀ : 1 < b₀ := hbsrc.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨2 * Cbig, b₀, by positivity, hb₀, ?_⟩
  intro b b' hb hb' hdiff D O hD g o S S' x Y hx hY p hp hpm G f hf heq hzero f₀ Q₀ N N₁
  obtain ⟨hg, hg', hclip, hsmall, hPoint⟩ := hR b b'
    ((le_max_right _ _).trans ((le_max_left _ _).trans hb))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hb')) hdiff D O hD
  obtain ⟨hS, hpoint⟩ := hPoint o x hx Y hY
  obtain ⟨F, hF, hFeq, hExt, hFbound⟩ := hsource b
    ((le_max_left _ _).trans ((le_max_left _ _).trans hb)) o x hx f hf heq hzero
  have hDb := hD.1
  have hσlow := hD.2.2.1
  have hσhigh := hD.2.2.2.1
  have hσ : 1 < D.σ := by linarith [Real.log_pos (hb₀.trans_le hb)]
  have hb1 := hb₀.trans_le hb
  have hb1' := hb₀.trans_le hb'
  have hlog : 1 + Real.log b ≤ 2 * D.σ := by linarith
  have hN := seminorm_ne_top x b J 6 f hf
  have hpf := spinParallel_near hn' x f hf
  have hN₁ := seminorm_ne_top x b J 10 (spinParallel x f) hpf
  let Nreal := N.toReal
  let N₁real := N₁.toReal
  have hNr : 0 ≤ Nreal := ENNReal.toReal_nonneg
  have hN₁r : 0 ≤ N₁real := ENNReal.toReal_nonneg
  have hvalue (q : Config S n) : ‖F (ambientConfig q)‖ ≤
      Ctest * Nreal * (spinSize x b J q).toReal ^ 7 := by
    refine (hFbound q).1.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hNr) (by positivity)
  have hpar (q : Config S n) : |inner ℝ (F (ambientConfig q)) (harmonic l (q x : Amb n))| ≤
      Ctest * N₁real * (spinSize x b J q).toReal ^ 11 := by
    refine (hFbound q).2.1.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hN₁r) (by positivity)
  have hsite (q : Config S n) : ENNReal.ofReal ‖F (ambientConfig q)‖ +
      ENNReal.ofReal (spinNoise b) * ∑ y, spinSiteDeriv F q y ≤
      ENNReal.ofReal (Csite * D.σ ^ k) * ENNReal.ofReal Nreal := by
    refine (hFbound q).2.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hlog₀ := Real.log_nonneg hb1.le
    have H := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log b by positivity) hlog k
    dsimp only [Csite]
    rw [mul_pow] at H
    exact (mul_le_mul_of_nonneg_left H hCs.le).trans_eq (by ring)
  have hHarm' (e q : Sph n) : ‖harmonic l (e : Amb n) - harmonic l q‖ ≤
      Ctest * ‖(e : Amb n) - q‖ :=
    (hHarm e q).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hHd' (e : Sph n) : ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ Ctest :=
    (hHd e).trans (le_max_right _ _)
  have hDcopy := hD
  obtain ⟨_, _, _, _, Kr, i, κ, C₀, ε, ε', hgEq, _, hreal⟩ := hDcopy
  have hreg := hreal.1.grid
  rw [hgEq] at hreg
  obtain ⟨U, hU, hUa⟩ := realized_action_continuation D hreal
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  have hbD : 0 < D.b := by rw [hDb]; exact zero_lt_one.trans hb1
  have hcD : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2 := by rw [hDb]; exact hclip
  obtain ⟨Q, hQ, hQeq, hread, hcentred⟩ := realized_centered_continuation D hreal hn' hbD
    (zero_lt_one.trans hσ) hcD e o Y b' J hb1' (spinSharp Y (spinRadius 1 b') p) F hF hFeq
  rw [hgEq] at hread
  let a := inner ℝ (harmonic l (e : Amb n)) (Q (fun _ => e))
  let raw := fun v => Q v - a • G v
  change ∃ f', (∀ e' : Sph n, Q (fun _ => e') = a • harmonic l e') ∧
    SpinTestNear b' f' ∧ SpinEquivariant f' ∧
    (∀ V : Config S' n, spinGood b' 3 V → f' (ambientConfig V) = raw (ambientConfig V)) ∧
    spinSemi Y b' J 6 f' = spinSemi Y b' J 6 raw ∧
    spinSemi Y b' J 10 (spinParallel Y f') = spinSemi Y b' J 10 (spinParallel Y raw) at hcentred
  obtain ⟨f', halign, hf'near, hf'eq, hf'read, hsemi, hsemi₁⟩ := hcentred
  have hread₀ (V : Config S' n) : Q (ambientConfig V) = Q₀ V := by
    rw [hread]
    change D.predictOn g o Y F V = D.predictOn g o Y f₀ V
    rw [predictOn_eq_lifted D g o Y hS F V, predictOn_eq_lifted D g o Y hS f₀ V]
    have hfun : (fun q : Config ((spinAux L (spinRadius 1 b)).Grp 0) n =>
        F (fun x => q (inputLabel g o x.1))) =
        fun q => f₀ (fun x => q (inputLabel g o x.1)) :=
      funext fun q => (hExt (fun x => q (inputLabel g o x.1))).eq_of_nhds
    rw [hfun]
  have hdiffQ (V : Config S' n) : DifferentiableAt ℝ Q (ambientConfig V) := by
    obtain ⟨W, hW, hWQ, hWV⟩ := hQ
    exact (hWQ.contDiffAt (hW.mem_nhds (hWV V))).differentiableAt (by simp)
  have hdiffG (V : Config S' n) : DifferentiableAt ℝ G (ambientConfig V) :=
    (spinLinear_smooth (l := l) hn' (spinSharp Y (spinRadius 1 b') p)).differentiable
      (by simp) _
  let V₀ : Config S' n := fun _ => e
  have hV₀ : spinGood b' 3 V₀ := by
    intro d hd
    simp only [V₀, sub_self, norm_zero]
    unfold spinNoise
    positivity
  let P₀ := stepPoint b b' J D φ o x Y hS V₀
  have hP₀ := hpoint V₀ hV₀
  have hPole₀ : P₀.pole = e := rfl
  have hSize₀ : P₀.outputSize = 1 := by
    change (spinSize Y b' J V₀).toReal = 1
    simp [spinSize, V₀]
  have hP₀b : P₀.D.b = b := hDb
  have hAmp := P₀.point_test_alignment hP₀ hSize₀ hT.le hCt.le F hF Nreal N₁real hNr hN₁r
    (by rw [hP₀b]; exact hvalue) (by rw [hP₀b]; exact hpar) hHarm'
  have heqAmp : inner ℝ (harmonic l (P₀.pole : Amb n))
      (P₀.D.predictOn P₀.grid P₀.o P₀.Y F P₀.V) = a := by
    rw [hPole₀]
    change inner ℝ (harmonic l (e : Amb n)) (D.predictOn g o Y F V₀) = _
    rw [← hread V₀]
    rfl
  change |inner ℝ (harmonic l (P₀.pole : Amb n))
      (P₀.D.predictOn P₀.grid P₀.o P₀.Y F P₀.V)| ≤ _ ∧ _ at hAmp
  rw [heqAmp, hP₀b] at hAmp
  have ha : |a| ≤ Ca * (N₁real + spinNoise b * Nreal) := by
    refine hAmp.1.trans ?_
    dsimp only [Ca]
    nlinarith only [mul_nonneg (show 0 ≤ Ctest * 2 ^ 11 by positivity)
      (show 0 ≤ spinNoise b * Nreal by positivity),
      mul_nonneg (show 0 ≤ Ctest ^ 2 * (T + 1) * 2 ^ 7 by positivity) hN₁r]
  have ha₀ : |a| ≤ Ca₀ * Nreal := hAmp.2
  have hRaw (V : Config S' n) (hV : spinGood b' 3 V) (u : S' → Amb n)
      (hu : SpinVelocity Y b' V u) :
      ‖fderiv ℝ raw (ambientConfig V) u‖ ≤ Nreal / 3 * (spinSize Y b' J V).toReal ^ 6 ∧
      ‖fderiv ℝ (spinParallel Y raw) (ambientConfig V) u‖ ≤
        (N₁real / 3 + 2 * Cbig * spinNoise b * Nreal) * (spinSize Y b' J V).toReal ^ 10 := by
    let P := stepPoint b b' J D φ o x Y hS V
    have hP := hpoint V hV
    have hPb : P.D.b = b := hDb
    let g₀ := spinNoise b
    let M := 2 * B / L + Cv * (g₀ * D.σ ^ 38)
    let A' := P.outputSize
    have hM : 0 < M := by dsimp only [M, g₀]; positivity
    have hMM : M ≤ Mmax := by dsimp only [M, Mmax, g₀]; linarith only [hsmall]
    have hQd := P.point_test_derivative hP hM hMM (by positivity : 0 ≤ 2 * B + 1)
      hT.le hH hCt.le hCsite.le hn' A hreg hY U hU hUa f F
      (by rw [hPb]; exact hf) heq hF (by rw [hPb]; exact hExt) hHarm' hHd'
      (by rw [hPb]; exact hvalue) (by rw [hPb]; exact hsite) Q (hdiffQ V) hread u hu
    have hPole := P.pole_eq hY
    change ‖fderiv ℝ Q (ambientConfig V) u‖ ≤ _ ∧
      |inner ℝ (fderiv ℝ Q (ambientConfig V) u) (harmonic l (P.pole : Amb n))| ≤ _ at hQd
    rw [hPb, hPole] at hQd
    change ‖fderiv ℝ Q (ambientConfig V) u‖ ≤
      M * (2 * A') ^ 6 * Nreal + Cd * g₀ * Nreal * A' ^ 7 + g₀ * Nreal ∧
      |inner ℝ (fderiv ℝ Q (ambientConfig V) u) (harmonic l (V Y : Amb n))| ≤
        M * (2 * A') ^ 10 * N₁real + Cd * g₀ * Nreal * A' ^ 8 + g₀ * Nreal at hQd
    have hDg := hGbound b' ((le_max_left _ _).trans ((le_max_right _ _).trans hb'))
      (g.index o) p hp hpm Y hY V u hu
    have hGerr : ‖a • fderiv ℝ G (ambientConfig V) u‖ ≤ Cr * g₀ * Nreal := by
      rw [norm_smul, Real.norm_eq_abs]
      have H := (mul_le_mul ha₀ hDg (norm_nonneg _) (mul_nonneg hCa₀ hNr))
      refine H.trans ?_
      have H' := mul_le_mul_of_nonneg_left hg' (show 0 ≤ Ca₀ * Nreal * Bg by positivity)
      dsimp only [Cr, g₀]
      nlinarith only [H']
    have hrawD : fderiv ℝ raw (ambientConfig V) u =
        fderiv ℝ Q (ambientConfig V) u - a • fderiv ℝ G (ambientConfig V) u := by
      change fderiv ℝ (Q - a • G) (ambientConfig V) u = _
      rw [fderiv_sub (hdiffQ V) ((hdiffG V).const_smul a), fderiv_const_smul (hdiffG V)]
      rfl
    have hrawDiff : DifferentiableAt ℝ raw (ambientConfig V) :=
      (hdiffQ V).sub ((hdiffG V).const_smul a)
    have hu₀ : u Y = 0 := by
      apply norm_eq_zero.mp
      simpa [euclNorm] using (hu Y).2
    have hlong := longitudinal_fixed_centre_deriv hn' Y V raw hrawDiff u hu₀
    have hlongerr : |inner ℝ (a • fderiv ℝ G (ambientConfig V) u)
        (harmonic l (V Y : Amb n))| ≤ Cr * g₀ * Nreal :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_harmonic_le _ _)).trans hGerr)
    have hMbig : M ≤ 2 * B / L + Cbig * g₀ * D.σ ^ 38 := by
      have hh : Cv ≤ Cbig := by dsimp only [Cbig]; linarith
      have H := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ g₀ * D.σ ^ 38)
      dsimp only [M]
      nlinarith only [H]
    have hCder : Cd ≤ Cbig := by dsimp only [Cbig]; linarith
    have hCerr : Cr + 1 ≤ Cbig := by dsimp only [Cbig]; linarith
    have hAs := hP.sizeLower
    have hAe := hP.sizeUpper
    have hArithmetic := harith b D.σ A' Nreal N₁real
      ((le_max_right _ _).trans ((le_max_right _ _).trans hb)) hσ.le hσhigh hAs hAe hNr hN₁r
    have h6 := mul_le_mul_of_nonneg_right hMbig (show 0 ≤ (2 * A') ^ 6 * Nreal by positivity)
    have h10 := mul_le_mul_of_nonneg_right hMbig (show 0 ≤ (2 * A') ^ 10 * N₁real by positivity)
    have h7 := mul_le_mul_of_nonneg_right hCder (show 0 ≤ g₀ * Nreal * A' ^ 7 by positivity)
    have h8 := mul_le_mul_of_nonneg_right hCder (show 0 ≤ g₀ * Nreal * A' ^ 8 by positivity)
    have hE := mul_le_mul_of_nonneg_right hCerr (show 0 ≤ g₀ * Nreal by positivity)
    constructor
    · rw [hrawD]
      refine (norm_sub_le _ _).trans ((add_le_add hQd.1 hGerr).trans ?_)
      refine le_trans ?_ hArithmetic.1
      dsimp only [g₀] at h6 h7 hE ⊢
      nlinarith only [h6, h7, hE]
    · rw [Real.norm_eq_abs, hlong, hrawD, inner_sub_left]
      refine (abs_sub _ _).trans ((add_le_add hQd.2 hlongerr).trans ?_)
      refine le_trans ?_ hArithmetic.2
      dsimp only [g₀] at h10 h8 hE ⊢
      nlinarith only [h10, h8, hE]
  have ⟨hsem₆, hsem₁₀⟩ := close_contraction x Y b b' J f raw hf hpf
    (show 0 ≤ 2 * Cbig by positivity) hg.le (fun V hV u hu => (hRaw V hV u hu).1)
    (fun V hV u hu => (hRaw V hV u hu).2)
  refine ⟨a, f', ?_, hf'near, hf'eq, ?_, ?_, ?_, ?_⟩
  · intro e'
    rw [← hread₀ (fun _ => e')]
    exact halign e'
  · intro V hV
    rw [hf'read V hV, ← hread₀ V]
  · have hCa' : Ca ≤ 2 * Cbig := by dsimp only [Cbig]; linarith
    have HH := ha.trans (mul_le_mul_of_nonneg_right hCa'
      (show 0 ≤ N₁real + spinNoise b * Nreal by positivity))
    apply (ENNReal.ofReal_le_ofReal HH).trans
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Cbig),
      ENNReal.ofReal_add hN₁r (by positivity), ENNReal.ofReal_mul hg.le]
    change N ≠ ⊤ at hN
    change N₁ ≠ ⊤ at hN₁
    rw [show ENNReal.ofReal Nreal = N from ENNReal.ofReal_toReal hN,
      show ENNReal.ofReal N₁real = N₁ from ENNReal.ofReal_toReal hN₁]
  · rw [hsemi]
    exact hsem₆
  · rw [hsemi₁]
    exact hsem₁₀

end SigmaModel

