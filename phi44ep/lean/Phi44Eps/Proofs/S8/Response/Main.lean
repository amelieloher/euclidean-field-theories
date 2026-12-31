module

public import Phi44Eps.Statements.S8.ResponseStatements
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Instance

/-!
# Slow variation, the growth of an insertion and the lower bound of the response

Paper `paper/phi44eps.tex`, lines 2290–2356: (e.crit.slow), Lemma 8.1, and line 2322.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- The choice of the constants. -/
private theorem region (Cw : ℝ) {η : ℝ} (hη : 0 < η) : ForStaticConstants Cw fun K => 1 ≤ K.Rstar ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε < 1 / 100 → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R, K.Rstar ≤ R → IsWeak K ε g lam R → InRegion Cw η ε g lam R := by
  obtain ⟨r₂, hr₂, η', hη', h⟩ := exists_slow Cw
  refine (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => min η η') (fun _ _ => lt_min hη hη') fun _ _ => r₂).mono fun K hK h1 => ?_
  obtain ⟨⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h1
  refine ⟨hr₂.trans h6, fun ε h7 h8 g lam hgb R hR hw => ⟨hw.chi_lt_top, hw.mass.trans h3, hK ▸ hw.bounds, ?_, hw.coupling.trans (h5.trans (min_le_left _ _))⟩⟩
  exact h K hK h2 h3 h4 (h5.trans (min_le_right _ _)) h6 ε g lam h7 h8.le hgb R hR hw

private theorem le_rpow_mul {x y q a : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) (h : Real.log x - Real.log y ≤ a * Real.log q) : x ≤ q ^ a * y := by
  rw [Real.rpow_def_of_pos hq, ← Real.log_le_log_iff hx (mul_pos (Real.exp_pos _) hy), Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp]
  linarith

private theorem LogD.log {f : ℝ → ℝ} {κ S : ℝ} (h : LogD f κ S) (h0 : 0 < f S) : HasDerivAt (fun t => Real.log (f t)) (S⁻¹ * κ) S :=
  (HasDerivAt.log h h0.ne').congr_deriv (by field_simp)

private theorem flowParam (h0 : 0 ≤ ε) (h1 : ε < 1 / 100) (hgb : IsFerroParam g (-lam)) : IsFlowParam ε g lam := ⟨h0, h1.le.trans (by norm_num), hgb⟩

section Response

variable (hp : IsFlowParam ε g lam) (hr : 0 < r) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hr hR hχ

private theorem response_eq : response ε g lam R r = dSum ε g lam R (flowKernel ε r) 1 (wOne 1) / cutChi ε g lam R := by
  rw [response, insertedChi_eq hp (isInsertion_flowKernel hp hr) (decays_flowKernel hp hr) hR hχ]

private theorem response_pos : 0 < response ε g lam R r := div_pos (insertedChi_pos hp hR hχ hr) (shapeSeries ε g lam R hp hR hχ).chi_pos

/-- The equation of the response (e.crit.theta). -/
private theorem logD_response : LogD (fun S => response ε g lam S r) (alphaExp ε * runningMass ε g lam R + massLoop ε g lam R - insertedMassLoop ε g lam R r) R := by
  have h := (logD_inserted hp hR hχ hr).div (logD_chi hp hR hχ) (shapeSeries ε g lam R hp hR hχ).chi_pos.ne'
  have e : (fun S => response ε g lam S r) =ᶠ[𝓝 R] fun S => dSum ε g lam S (flowKernel ε r) 1 (wOne 1) / cutChi ε g lam S := by
    filter_upwards [finite_nhds hp hR hχ] with S hS
    exact response_eq hp hr hS.1 hS.2
  refine (HasDerivAt.congr_of_eventuallyEq h e).congr_deriv ?_
  rw [e.self_of_nhds, mass_eq]
  ring

end Response

/-! ### The integrals -/

private theorem scalar_two {t R X X' V V' D' A : ℝ} (ht : 0 < t) (hR : 0 < R) (hX : 0 < X) (h1 : V' ≤ 8 * (X' * V / X)) (h2 : D' ≤ (46 * A + 2) * (X' * V / X * (R * R))) :
    t ^ 2 / R ^ 3 / X ^ 4 * V' + t ^ 2 / R ^ 3 / X ^ 4 / R ^ 2 * D' ≤ (276 * A + 60) * (t ^ 2 / R ^ 3 / (6 * X ^ 4) * V) * (X' / X) := by
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t ^ 2 / R ^ 3 / X ^ 4 by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t ^ 2 / R ^ 3 / X ^ 4 / R ^ 2 by positivity)
  refine (add_le_add h3 h4).trans_eq ?_
  field_simp
  ring

private theorem scalar_three {t R X X' V W' A M : ℝ} (ht : 0 < t) (hR : 0 < R) (hX : 0 < X) (hX' : 0 < X') (hA : 0 ≤ A) (hM : X ≤ M * t)
    (h : W' ≤ (8 * A + 100) * (X' * (V * V) / (X * X))) :
    t ^ 3 / R ^ 6 / X ^ 6 * W' ≤ 36 * M * (8 * A + 100) * (t ^ 2 / R ^ 3 / (6 * X ^ 4) * V) ^ 2 * (X' / X) := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ t ^ 3 / R ^ 6 / X ^ 6 by positivity)
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ (8 * A + 100) * (t ^ 3 * X' * V ^ 2 / (R ^ 6 * X ^ 9)) by positivity)
  calc _ = (8 * A + 100) * (t ^ 3 * X' * V ^ 2 / (R ^ 6 * X ^ 9)) * X := by field_simp
    _ ≤ _ := h2
    _ = _ := by field_simp; ring

private theorem scalar_one {X X' R M' A : ℝ} (hX : 0 < X) (h : M' ≤ (4 * A + 1) * (X' * (R * R))) : M' ≤ (4 * A + 1) * R ^ 2 * (X' / X) * X := by
  refine h.trans_eq ?_
  field_simp

private theorem scalar_term (a b c v : ℝ) : a * v * (1 + c / b) = a * (1 * v) + a / b * (c * v) := by ring

section Integrals

variable (hp : IsFlowParam ε g lam) (hr : 0 < r) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hr hR hχ

private theorem hasSum_two : HasSum (fun x : PinnedFamily Site (2 * 2) => insertedShapeWeight ε g lam R (flowKernel ε r) x.1 *
      (1 + ‖scaledSite R (x.1 (0 : Fin 4)) - scaledSite R (x.1 (1 : Fin 4))‖ ^ 2))
    ((R ^ alphaExp ε) ^ 2 / R ^ 3 / cutChi ε g lam R ^ 4 * dSum ε g lam R (flowKernel ε r) 2 (wOne 2) +
      (R ^ alphaExp ε) ^ 2 / R ^ 3 / cutChi ε g lam R ^ 4 / R ^ 2 * dSum ε g lam R (flowKernel ε r) 2 wDist₂) := by
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have h1 := (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_one 2)).1.hasSum.mul_left ((R ^ alphaExp ε) ^ 2 / R ^ 3 / cutChi ε g lam R ^ 4)
  have h2 := (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two isSlow_dist₂).1.hasSum.mul_left ((R ^ alphaExp ε) ^ 2 / R ^ 3 / cutChi ε g lam R ^ 4 / R ^ 2)
  refine (h1.add h2).congr_fun fun x => ?_
  rw [insertedShapeWeight_fin, rpow_two, rpow_eps hR, scaled_dist hR]
  exact scalar_term _ _ _ _

private theorem hasSum_three : HasSum (fun x : PinnedFamily Site (2 * 3) => insertedShapeWeight ε g lam R (flowKernel ε r) x.1)
    ((R ^ alphaExp ε) ^ 3 / R ^ 6 / cutChi ε g lam R ^ 6 * dSum ε g lam R (flowKernel ε r) 3 (wOne 3)) := by
  have h1 := (hasDerivWithinAt_rSum hp (isInsertion_flowKernel hp hr) (decays_flowKernel hp hr) hR hχ (n := 3) (by norm_num) (isSlow_one 3)).1.hasSum.mul_left
    ((R ^ alphaExp ε) ^ 3 / R ^ 6 / cutChi ε g lam R ^ 6)
  refine h1.congr_fun fun x => ?_
  rw [insertedShapeWeight_fin, rpow_three hR, wOne, one_mul]

private theorem hasSum_dist : HasSum (fun x : Site => siteNorm x ^ 2 * insertedCumulant ε g lam R (flowKernel ε r) (![0, x] : Fin 2 → Site)) (dSum ε g lam R (flowKernel ε r) 1 wDist₁) := by
  have h1 := pinnedEquiv.hasSum_iff.2 (hasDerivWithinAt_rSum hp (isInsertion_flowKernel hp hr) (decays_flowKernel hp hr) hR hχ le_rfl isSlow_dist₁).1.hasSum
  refine h1.congr_fun fun x => ?_
  have h3 : wDist₁ (pinnedEquiv x).1 = siteNorm x ^ 2 := by
    change siteNorm (0 - x) ^ 2 = _
    rw [zero_sub, siteNorm, siteNorm, show siteToSpace (-x) = -siteToSpace x by ext i; simp [siteToSpace], norm_neg]
  exact congrArg (· * _) h3.symm

end Integrals

end InsertionResponse

open InsertionResponse

/-- **Slow variation** (e.crit.slow, line 2292). -/
theorem slowVariation : Phi44Eps.SlowVariation.Stmt := by
  refine Eventually.of_forall fun Cw => (region Cw one_pos).mono fun K _ ⟨hK, h⟩ => ⟨1 / 100, by norm_num, fun ε h0 h1 g lam hgb => ?_⟩
  have hp := flowParam h0 h1 hgb
  have key (R : ℝ) (hR : K.Rstar ≤ R) (hw : IsWeak K ε g lam R) : 0 < runningCoupling ε g lam R ∧
      HasDerivAt (fun S => Real.log (runningCoupling ε g lam S)) (R⁻¹ * (ε + 4 * massLoop ε g lam R - couplingLoop ε g lam R)) R ∧
      -(1 / 8) ≤ ε + 4 * massLoop ε g lam R - couplingLoop ε g lam R ∧ ε + 4 * massLoop ε g lam R - couplingLoop ε g lam R ≤ 1 / 8 := by
    have hs := (h ε h0 h1 g lam hgb R hR hw).slow
    have hd : LogD (runningCoupling ε g lam) _ R := (runningEquations ε g lam R hp (one_pos.trans_le (hK.trans hR)) hw.chi_lt_top).2.2.2.2.2.2
    exact ⟨hs.coupling, LogD.log hd hs.coupling, by linarith [hs.massLoop.1, hs.couplingLoop.2], by linarith [hs.massLoop.2, hs.couplingLoop.1]⟩
  refine ⟨fun R hR hw => ?_, fun r R hr hrR hw => ?_⟩
  · have hR0 := one_pos.trans_le (hK.trans hR)
    have hs := (h ε h0 h1 g lam hgb R hR hw).slow
    have he := runningEquations ε g lam R hp hR0 hw.chi_lt_top
    obtain ⟨k1, k2, k3, k4⟩ := key R hR hw
    refine ⟨he.1, k1, he.2.2.2.2.2.2.differentiableAt, ?_, ?_, ?_⟩
    · rw [k2.deriv, mul_inv_cancel_left₀ hR0.ne']
      exact abs_le.2 ⟨k3, k4⟩
    · linarith [hs.mass.1, hs.massLoop.2]
    · linarith [hs.mass.2, hs.massLoop.2]
  · have hr0 := one_pos.trans_le (hK.trans hr)
    have hg (S : ℝ) (hS : S ∈ Icc r R) := key S (hr.trans hS.1) (hw S hS)
    obtain ⟨h2, h3⟩ := log_growth hr0 hrR (fun S hS => (hg S hS).2.1) fun S hS => (hg S hS).2.2
    have hq : 0 < R / r := div_pos (hr0.trans_le hrR) hr0
    exact ⟨le_rpow_mul (hg r ⟨le_rfl, hrR⟩).1 (hg R ⟨hrR, le_rfl⟩).1 hq (by linarith), le_rpow_mul (hg R ⟨hrR, le_rfl⟩).1 (hg r ⟨le_rfl, hrR⟩).1 hq h3⟩

private theorem response_start {Cw η ε : ℝ} {g : ℝ≥0∞} {lam r : ℝ} (hp : IsFlowParam ε g lam) (hr : 0 < r) (h : InRegion Cw η ε g lam r) :
    5 / 4 ≤ response ε g lam r r ∧ response ε g lam r r ≤ 7 / 4 := by
  rw [response_self hp hr h.finite]
  constructor <;> linarith [h.slow.mass.1, h.slow.mass.2, h.slow.massLoop.1, h.slow.massLoop.2]

/-- **Lemma 8.1, Growth of an insertion** (line 2306). -/
theorem insertionGrowth : Phi44Eps.InsertionGrowth.Stmt := by
  filter_upwards [eventually_ge_atTop 0] with Cw hCw
  obtain ⟨A, hA, C, hC, η, hη, hsys⟩ := exists_system hCw
  obtain ⟨_, _, M, hM, hχb⟩ := exists_chi_bounds
  have hC1 : 0 ≤ 276 * A := by positivity
  have hC2 : 0 ≤ 36 * M * (8 * A + 100) := by positivity
  refine ⟨5 / 4, by norm_num, 7 / 4 + C * 8 + (276 * A + 60) + 36 * M * (8 * A + 100) + (4 * A + 1), (region Cw hη).mono fun K _ ⟨hK, h⟩ => ⟨1 / 100, by norm_num, ?_⟩⟩
  intro ε h0 h1 g lam hgb r R₁ hr hrR hw
  have hp := flowParam h0 h1 hgb
  have hr1 := hK.trans hr
  have hr0 := one_pos.trans_le hr1
  have hreg (S : ℝ) (hS : S ∈ Icc r R₁) := h ε h0 h1 g lam hgb S (hr.trans hS.1) (hw S hS)
  obtain ⟨hS, hι⟩ := hsys ε g lam r R₁ hp hr1 hrR hreg
  have hst := response_start hp hr0 (hreg r ⟨le_rfl, hrR⟩)
  refine ⟨⟨hst.1, hst.2.trans (by linarith)⟩, fun R hR => ?_⟩
  have hR0 := hr0.trans_le hR.1
  have hχ := (hreg R hR).finite
  have hg := (hreg R hR).slow.coupling
  have hθ := response_pos hp hr0 hR0 hχ
  have hX := (shapeSeries ε g lam R hp hR0 hχ).chi_pos
  have ht : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR0 _
  have hθe := response_eq hp hr0 hR0 hχ
  refine ⟨insertionSeriesConverge hp (isInsertion_flowKernel hp hr0) (decays_flowKernel hp hr0) hR0 hχ, insertedChi_pos hp hR0 hχ hr0,
    LogD.log (logD_response hp hr0 hR0 hχ) hθ, insertedMassLoop_nonneg hp hR0 hχ hr0, ?_, ?_, ?_, ?_⟩
  · refine (hι R hR).2.trans ((mul_le_mul_of_nonneg_left (hS.iota_le hrR R hR).1 (mul_nonneg hC hg.le)).trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hg.le
  · have h2 := hasSum_two hp hr0 hR0 hχ
    refine ⟨h2.summable, h2.tsum_eq.trans_le ((scalar_two ht hR0 hX (hS.bound_two hrR R hR) (hS.bound_two_dist hrR R hR)).trans ?_)⟩
    rw [← hθe, ← coupling_eq' hR0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hg.le) hθ.le
  · have h2 := hasSum_three hp hr0 hR0 hχ
    refine ⟨h2.summable, h2.tsum_eq.trans_le ((scalar_three ht hR0 hX (hS.pos R hR).2.1 hA (hχb ε g lam R hp hR0 (hreg R hR).strip).2 (hS.bound_three hrR R hR)).trans ?_)⟩
    rw [← hθe, ← coupling_eq' hR0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hθ.le
  · have h2 := hasSum_dist hp hr0 hR0 hχ
    refine ⟨h2.summable, h2.tsum_eq.trans_le ((scalar_one hX (hS.bound_dist hrR R hR)).trans ?_)⟩
    rw [← hθe]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hθ.le) hX.le

/-- **The lower bound of the response** (line 2322). -/
theorem responseLowerBound : Phi44Eps.ResponseLowerBound.Stmt := by
  filter_upwards [eventually_ge_atTop 0] with Cw hCw
  obtain ⟨A, hA, C, hC, η, hη, hsys⟩ := exists_system hCw
  refine ⟨5 / 4, by norm_num, 7 / 4, (region Cw hη).mono fun K _ ⟨hK, h⟩ => ⟨1 / 100, by norm_num, ?_⟩⟩
  intro ε h0 h1 g lam hgb r R hr hrR hw
  have hp := flowParam h0 h1 hgb
  have hr1 := hK.trans hr
  have hr0 := one_pos.trans_le hr1
  have hreg (S : ℝ) (hS : S ∈ Icc r R) := h ε h0 h1 g lam hgb S (hr.trans hS.1) (hw S hS)
  obtain ⟨hS, -⟩ := hsys ε g lam r R hp hr1 hrR hreg
  have hrr : r ∈ Icc r R := ⟨le_rfl, hrR⟩
  have hRR : R ∈ Icc r R := ⟨hrR, le_rfl⟩
  have hst := response_start hp hr0 (hreg r hrr)
  have hS0 (S : ℝ) (hS : S ∈ Icc r R) := hr0.trans_le hS.1
  have hθ (S : ℝ) (hS : S ∈ Icc r R) := response_pos hp hr0 (hS0 S hS) (hreg S hS).finite
  have hrate (S : ℝ) (hS' : S ∈ Icc r R) : 1 ≤ alphaExp ε * runningMass ε g lam S + massLoop ε g lam S - insertedMassLoop ε g lam S r ∧
      alphaExp ε * runningMass ε g lam S + massLoop ε g lam S - insertedMassLoop ε g lam S r ≤ 7 / 4 := by
    have hs := (hreg S hS').slow
    have h2 := (hS.iota_le hrR S hS').2
    have h3 := insertedMassLoop_nonneg hp (hS0 S hS') (hreg S hS').finite hr0
    constructor <;> linarith [hs.mass.1, hs.mass.2, hs.massLoop.1, hs.massLoop.2]
  obtain ⟨h2, h3⟩ := log_growth hr0 hrR (fun S hS => LogD.log (logD_response hp hr0 (hS0 S hS) (hreg S hS).finite) (hθ S hS)) hrate
  have hq : 0 < R / r := div_pos (hS0 R hRR) hr0
  refine ⟨insertionSeriesConverge hp (isInsertion_flowKernel hp hr0) (decays_flowKernel hp hr0) (hS0 R hRR) (hreg R hRR).finite, (hS.iota_le hrR R hRR).2, (hrate R hRR).1, ?_, ?_⟩
  · have h4 : R / r * response ε g lam r r ≤ response ε g lam R r := by
      rw [← Real.log_le_log_iff (mul_pos hq (hθ r hrr)) (hθ R hRR), Real.log_mul hq.ne' (hθ r hrr).ne']
      linarith
    exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left hst.1 hq.le).trans h4)
  · refine (le_rpow_mul (hθ R hRR) (hθ r hrr) hq h3).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hst.2 (Real.rpow_nonneg hq.le _)

end Phi44Eps.Proofs
