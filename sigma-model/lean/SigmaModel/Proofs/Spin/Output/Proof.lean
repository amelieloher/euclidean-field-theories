module

public import SigmaModel.Proofs.Spin.Output.UniformScore
public import SigmaModel.Proofs.Spin.Output.Cutoff
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Spin.Cutoff.Profile
import SigmaModel.Proofs.Spin.Auxiliary.Potential

/-! SpinOutputRegular, u.s89.output, L5212–L5218. -/

public section

namespace SigmaModel

open MeasureTheory SpinOutput
open scoped ENNReal NNReal Matrix

theorem SpinOutputRegular.proof_of (hIso : Isometry.Stmt) (hCov : Covariance.Stmt) :
    SpinOutputRegular.Stmt := by
  classical
  intro n hn φ hφ A Fc c C hc _hC
  obtain ⟨L₀, hL₀, hpot⟩ :=
    realized_potential_estimate hIso SpinAuxPotentialBound.proof hn hφ A Fc c C hc
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL σpoly C_L A₀ d hCL hA₀ l a K hl ha hK
  obtain ⟨J, b₁, hJ, hb₁, hscales⟩ := output_scale_bound a K
  let R₀ := 400 * J
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  obtain ⟨Bpot, b₂, j, hBp, hb₂, hP⟩ := hpot L hL σpoly C_L A₀ d hCL hA₀ a R₀ ha hR₀
  obtain ⟨b₃, hb₃, hsmall⟩ := noise_small j (show 0 < Bpot⁻¹ by positivity)
  obtain ⟨N, hN, hcard⟩ := auxiliary_cardinality a ha L n
  obtain ⟨H, hH, hrows⟩ := kernel_rows hCov φ L A Fc
  obtain ⟨Cg, hCg, hgm⟩ := gaussian_norm_bound
  obtain ⟨_, _, hχ⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨hχs, _, hχone, hχzero, _⟩ := hχ 1 2 (by norm_num)
  obtain ⟨Kχ, hKχ⟩ := SpinCutoffBounds.profile_lipschitz (hχs.of_le (by simp)) hχone hχzero
  let B₀ := 2 * Real.exp 2 *
    (1 + ((1 + R₀) * N * N * H) * (H * R₀ + Cg * (1 + N) * (1 + Real.sqrt H)))
  let T := (Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l
  let C' := 1 + 2 * B₀ + T + 4 * (Kχ : ℝ) * (2 * J + 1) ^ 4
  let b₀ := max b₁ (max b₂ b₃)
  refine ⟨C', b₀, 72, by dsimp [C', B₀, T]; positivity,
    hb₁.trans_le (le_max_left _ _), ?_⟩
  intro b b' hb hb' hdiff D O hD g o S S' Y hY f M hM hf hm hfbound
  have hD₀ := hD
  obtain ⟨hbD, _, hσ₁, hσ₂, K', i, κ, P, ε, ε', hi, hpoly, hReal⟩ := hD
  have hO := hReal.1
  rw [hi] at hO
  have hbpos : 0 < b := zero_lt_one.trans (hb₁.trans_le ((le_max_left _ _).trans hb))
  have hDpos : 0 < D.b := by simpa only [hbD] using hbpos
  obtain ⟨hσ, hnoise, hnoise₁, hlog', hnoise', hR, hsm, hregion⟩ :=
    hscales b b' D.σ ((le_max_left _ _).trans hb) ((le_max_left _ _).trans hb') hdiff hσ₁ hσ₂
  let R := R₀ * D.σ ^ 12
  have hRpos : 0 < R := by dsimp only [R]; positivity
  have hRle : R ≤ D.σ ^ 20 := hR
  have hnoiseD : 0 < spinNoise D.b := by simpa only [hbD] using hnoise
  have hsmallD : spinNoise D.b * (2 * D.σ ^ 20) < 1 := by simpa only [hbD] using hsm
  have hσpos : 0 < D.σ := zero_lt_one.trans_le hσ
  have hg' : g.IsRegular A := hO.grid
  let X := spinAux L (spinRadius a b)
  have hfold := hReal.2.1
  have hex : D.ops.IsExact (X.per 0).step (X.per 1).step D.c₀ := by
    rw [hfold]
    exact auxiliary_exact hc hO
  have hCovPos : (spinCovCoords n D.ops.cov).PosDef :=
    covariance_coords_posDef (covariance_posDef hex) n
  obtain ⟨hcovrow, hpredrow, havgrow⟩ := hrows D O c C κ P ε ε' hO hfold
  have hb1 : 1 ≤ b := hb₁.le.trans ((le_max_left _ _).trans hb)
  obtain ⟨hcard₀, hcard₁⟩ := hcard b D.σ hb1 hσ (by linarith)
  obtain ⟨hact, hactsm, hacteq⟩ := auxiliary_action_smooth D hReal
  have hW (e : Sph n) : ContDiff ℝ (⊤ : ℕ∞) (D.reducedPotential g e) :=
    reduced_potential_smooth D e g A (by omega) hg' hDpos hσpos hsmallD hact hactsm hacteq
  have hj (e : Sph n) (w : X.Grp 1 × Fin n → ℝ) (hw : ‖w‖ ≤ R)
      (z : X.Grp 0 × Fin n → ℝ) :
      |D.reducedPotential g e (z,w)| ≤ 1 ∧ ‖fderiv ℝ (D.reducedPotential g e) (z,w)‖ ≤ 1 := by
    have Hjet := hP b ((le_max_left b₂ b₃).trans ((le_max_right _ _).trans hb))
      D O hD₀ e w hw z
    have hs := hsmall b D.σ ((le_max_right b₂ b₃).trans ((le_max_right _ _).trans hb))
      hσpos.le hσ₂
    have hs' : Bpot * spinNoise b ^ 2 * D.σ ^ j ≤ 1 := calc
      _ = Bpot * (spinNoise b * D.σ ^ j) * spinNoise b := by ring
      _ ≤ Bpot * Bpot⁻¹ * 1 := by gcongr
      _ = _ := by rw [mul_inv_cancel₀ hBp.ne', mul_one]
    constructor
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        ((Hjet 0 (by decide)).trans hs')
    · simpa only [norm_iteratedFDeriv_one] using
        ((Hjet 1 (by decide)).trans hs')
  let locate : X.Grp 1 → S' := auxOutputSite g o Y
  have hsite : locate 0 = Y := auxOutputSite_zero g o Y hY
  let read : Config (X.Grp 0) n → Config S n :=
    fun q x => q ((X.per 0).proj (x.1 - g.mat *ᵥ g.index o))
  let F : Config (X.Grp 0) n → Tensor n l := fun q => f (Bg.ambientConfig (read q))
  have hread : Measurable read := by unfold read; fun_prop
  have hF : StronglyMeasurable F := hm.comp_measurable hread
  have hFbound (q : Config (X.Grp 0) n) : ‖F q‖ ≤ M := hfbound _
  have hr' (R' : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (X.Grp 0) n) :
      F (rotConfig R' q) = Bg.tensorRot R' (F q) := hf R' (read q)
  have hWm (v : Config (X.Grp 1) n) : Measurable (D.potential g v) := by
    have h := fixed_potential_smooth D (SpinAuxiliary.pole v) g A (by omega) hg'
      hDpos hσpos hsmallD hact hactsm hacteq
      (id : (X.Grp 0 × Fin n → ℝ) → _) (fun _ => v) contDiff_id contDiff_const (fun _ => rfl)
    exact h.continuous.measurable
  have hEq (R' : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (X.Grp 1) n) :
      D.predict g F (rotConfig R' q) = Bg.tensorRot R' (D.predict g F q) :=
    auxiliary_predict_rotate D R' g q (auxiliary_action_rotate D hReal R') hnoiseD.le hσpos
      hsmallD hCovPos.posSemidef hWm F hF (hr' R') ⟨M,hFbound⟩
      (fun e => chart_readout_measurable e hnoiseD.le hσpos hsmallD)
  have hGauss : ∀ m : X.Grp 0 × Fin n → ℝ,
      (∫ z, ‖z‖ ∂Bg.gaussianCoords m (spinCovCoords n D.ops.cov)) ≤
        ‖m‖ + Cg * (1 + (Fintype.card (X.Grp 0 × Fin n) : ℝ)) * (1 + Real.sqrt H) :=
    hgm _ hCovPos.posSemidef H (by linarith) (covariance_diag_le D hcovrow)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  obtain ⟨P', hequiv, hval, ⟨U, hU, hcont, hmem⟩, hderiv⟩ :=
    region_prediction_regular D g Y locate hsite F hex hCovPos hnoiseD hσpos
      hRpos hRle hsmallD hEq hW hj hF hM
      (B := B₀ * M * D.σ ^ 72) (by positivity) hFbound
      (fun q hq => uniform_region_score D g Y locate hsite hex (by omega)
        hσ hnoiseD H N R₀ Cg hH hN hR₀ hCg hcard₀ hcard₁ hpredrow havgrow
        hGauss hW (fun e w hw z => (hj e w hw z).1) q hq M hM)
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hreg := (hregion (g.index o) n Y hY).1
  have hcards := (hregion (g.index o) n Y hY).2
  have hnear : SpinTestNear b' P' := ⟨U,hU,hcont, fun q hq => hmem q (by
    simpa only [hbD, R, R₀] using hreg q hq)⟩
  have hv (q : Config S' n) : spinGood b' 3 q → ‖P' (Bg.ambientConfig q)‖ ≤ M :=
    fun hq => (hderiv q (by simpa only [hbD, R, R₀] using hreg q hq)).1
  have hd (q : Config S' n) (hq : spinGood b' 3 q) (y : S') (v : Amb n)
      (hv : ‖v‖ ≤ 1) (ht : inner ℝ (q y : Amb n) v = 0) :=
    (hderiv q (by simpa only [hbD, R, R₀] using hreg q hq)).2 y v hv ht
  have hnoise'pos : 0 < spinNoise b' :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hb₁.trans_le ((le_max_left _ _).trans hb')]))
  let B := 2 * (B₀ * M * D.σ ^ 72 * (spinNoise b)⁻¹) + T * M
  have hcut := cutoff_prediction hM (show 0 < spinNoise b' * Real.log b' ^ 2 by positivity)
    hKχ P' hnear (fun R' q _ => hequiv R' q) hv
    (B := B) (fun q hq y v hv ht => by simpa only [hbD, B, T] using hd q hq y v hv ht)
  let out := fun p => spinChordCutoff (Bg.descendingCutoff 1 2) b' p • P' p
  refine ⟨out,hcut.1,hcut.2.1,fun q => ?_⟩
  obtain ⟨he,hnorm,hder⟩ := hcut.2.2 q
  have hval' : P' (Bg.ambientConfig q) = D.predictOn g o Y f q := by
    rw [hval q]
    unfold SpinAuxiliary.predictOn
    congr 1
    funext y
    simp only [locate, Function.comp_apply, auxOutputSite]
    split <;> rfl
  refine ⟨by simpa only [out, hval'] using he, hnorm, fun y => (hder y).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hσpow : 1 ≤ D.σ ^ 72 := one_le_pow₀ hσ
  have hσpow' : D.σ ^ 40 ≤ D.σ ^ 72 := pow_le_pow_right₀ hσ (by decide)
  have hginv : 1 ≤ (spinNoise b)⁻¹ := (one_le_inv₀ hnoise).mpr hnoise₁
  have hcutbound : 2 * (Kχ : ℝ) * M * (spinBonds S').card /
      (spinNoise b' * Real.log b' ^ 2) ≤
        4 * (Kχ : ℝ) * (2 * J + 1) ^ 4 * M * (spinNoise b)⁻¹ * D.σ ^ 72 := by
    rw [div_eq_mul_inv, _root_.mul_inv_rev,
      mul_comm ((Real.log b' ^ 2)⁻¹) ((spinNoise b')⁻¹)]
    have hlog : 1 ≤ Real.log b' ^ 2 := one_le_pow₀ hlog'
    calc
      _ ≤ 2 * (Kχ : ℝ) * M * ((2 * J + 1) ^ 4 * D.σ ^ 40) *
          ((2 * (spinNoise b)⁻¹) * 1) := by
        gcongr
        exact inv_le_one_of_one_le₀ hlog
      _ ≤ _ := by
        calc
          _ = 4 * (Kχ : ℝ) * (2 * J + 1) ^ 4 * M * (spinNoise b)⁻¹ * D.σ ^ 40 := by ring
          _ ≤ _ := by gcongr
  have ht : T * M ≤ T * M * (spinNoise b)⁻¹ * D.σ ^ 72 := by
    calc
      _ ≤ T * M * (spinNoise b)⁻¹ := le_mul_of_one_le_right (by positivity) hginv
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hσpow
  dsimp only [B, C']
  nlinarith only [hcutbound, ht, mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hnoise.le))
    (pow_nonneg hσpos.le 72)]

end SigmaModel
