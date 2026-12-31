module

public import Phi44Eps.Proofs.S8.Response.Barrier
public import Phi44Eps.Proofs.S8.Response.Weak
public import Phi44Eps.Statements.S8.Insertion
import Phi44Eps.Proofs.S7.Coupling.Bounds
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Running.Derivative
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.HeatMoment
import Phi44Eps.Proofs.S8.Response.Primes

/-!
# The rates in the weak region, and the system of the insertion

Paper `paper/phi44eps.tex`, lines 2290–2302 and 2339–2356. In the weak region with small `δ`, `g_w` and `ε`: `4/3 ≤ α y_R ≤ 17/10`, `ρ_R, σ_R ≤ 1/100`; and the sums of the primed cumulants satisfy `System`
of `Barrier.lean`, with a constant that depends on `C_w` only.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- The numbers of (e.crit.slow) at the length `R`. -/
structure Slow (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  coupling : 0 < runningCoupling ε g lam R
  mass : 4 / 3 ≤ alphaExp ε * runningMass ε g lam R ∧ alphaExp ε * runningMass ε g lam R ≤ 17 / 10
  massLoop : 0 ≤ massLoop ε g lam R ∧ massLoop ε g lam R ≤ 1 / 100
  couplingLoop : 0 ≤ couplingLoop ε g lam R ∧ couplingLoop ε g lam R ≤ 1 / 100

/-- The rates for small `g_w` and `ε` (line 2291). -/
theorem exists_slow (Cw : ℝ) : ∃ r₂ ≥ (1 : ℝ), ∃ η > (0 : ℝ), ∀ K : StaticConstants, K.Cw = Cw → 0 < K.δ → K.δ ≤ 1 / 10 → 0 < K.gw → K.gw ≤ η → r₂ ≤ K.Rstar →
    ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 100 → IsFerroParam g (-lam) → ∀ R, K.Rstar ≤ R → IsWeak K ε g lam R → Slow ε g lam R := by
  obtain ⟨r₂, hr₂, c, -, C, h⟩ := couplingEquationBounds Cw
  refine ⟨r₂, hr₂, 1 / (100 * (|C| + 1)), by positivity, fun K hK h1 h2 h3 h4 h5 ε g lam h6 h7 hgb R hR hw => ?_⟩
  obtain ⟨g1, -, -, g2, g3, g4, g5, -⟩ := h K hK h1 h2 h3 ε g lam R ⟨h6, h7.trans (by norm_num), hgb⟩ (h5.trans hR) hw
  have h8 : C * runningCoupling ε g lam R ≤ 1 / 100 := by
    have h9 := hw.coupling.trans h4
    rw [le_div_iff₀ (by positivity)] at h9
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) g1.le]
  have h9 := abs_le.1 (hw.mass.trans h2)
  refine ⟨g1, ⟨?_, ?_⟩, ⟨g2, g3.trans h8⟩, ⟨g4, g5.trans h8⟩⟩
  · rw [alphaExp]
    linarith [mul_nonneg h6 (show 0 ≤ runningMass ε g lam R by linarith)]
  · rw [alphaExp]
    linarith [mul_nonneg (sub_nonneg.2 h7) (show 0 ≤ runningMass ε g lam R by linarith)]

theorem mass_eq : alphaExp ε * cutMass ε R * cutChi ε g lam R = alphaExp ε * runningMass ε g lam R := by rw [runningMass, mul_assoc]

private theorem scalar_sigma {p e X V L : ℝ} (hX : X ≠ 0) (hV : V ≠ 0) (he : e ≠ 0) :
    1 / 2 * (p * (8 * (X * V) - L)) = (4 * (p * X) - p * e / (12 * (e / (6 * X ^ 4) * V) * X ^ 4) * L) * V := by
  field_simp
  ring

private theorem scalar_iota {p X X' D R V V' t : ℝ} (hX : X ≠ 0) (hV : V ≠ 0) (hR : R ≠ 0) (ht : t ≠ 0) (hX' : X' ≠ 0) :
    p / (2 * X') * (D / R ^ 3 * V') = 3 * (p * X) * D * (X / t) ^ 2 * (t ^ 2 / R ^ 3 / (6 * X ^ 4) * V) * (V' * X / (X' * V)) := by
  field_simp
  ring

section Equations

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hR hχ

theorem logD_chi : LogD (cutChi ε g lam) (alphaExp ε * cutMass ε R * cutChi ε g lam R - massLoop ε g lam R) R := by
  rw [mass_eq]
  exact (runningEquations ε g lam R hp hR hχ).2.2.2.2.1

theorem logD_two (hV : 0 < rSum (cutLaw ε g lam R 0) 2 (wOne 2)) :
    LogD (fun S => rSum (cutLaw ε g lam S 0) 2 (wOne 2)) (4 * (alphaExp ε * cutMass ε R * cutChi ε g lam R) - couplingLoop ε g lam R) R := by
  have e (S : ℝ) : FlowRunning.cumulantSum ε g lam 2 S = rSum (cutLaw ε g lam S 0) 2 (wOne 2) := tsum_congr fun x => (one_mul _).symm
  have h := FlowRunning.hasDerivAt_cumulantSum hp hR hχ one_le_two
  rw [FlowRunning.pairSum_two hp hR, show FlowRunning.cumulantSum ε g lam 2 = fun S => rSum (cutLaw ε g lam S 0) 2 (wOne 2) from funext e] at h
  refine h.congr_deriv (congrArg (R⁻¹ * ·) ?_)
  rw [couplingLoop, FlowRunning.coupling_eq, e]
  exact scalar_sigma (shapeSeries ε g lam R hp hR hχ).chi_pos.ne' hV.ne' (Real.rpow_pos_of_pos hR _).ne'

variable (hr : 0 < r)
include hr

theorem logD_inserted : LogD (fun S => dSum ε g lam S (flowKernel ε r) 1 (wOne 1)) (2 * (alphaExp ε * cutMass ε R * cutChi ε g lam R) - insertedMassLoop ε g lam R r) R := by
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have h0 := insertedChi_pos hp hR hχ hr
  refine (flow_chi hp hQ hd hR hχ).congr_deriv (congrArg (R⁻¹ * ·) ?_)
  rw [insertedMassLoop_eq, ← cutChi_eq hp hR]
  rw [insertedChi_eq hp hQ hd hR hχ] at h0 ⊢
  field_simp
  ring

omit hχ in
private theorem dSum_nonneg {n : ℕ} (hn : 1 ≤ n) {W : (Fin (2 * n) → Site) → ℝ} (hW : ∀ x, 0 ≤ W x) : 0 ≤ dSum ε g lam R (flowKernel ε r) n W :=
  tsum_nonneg fun x => mul_nonneg (hW _) (insertedCumulant_nonneg hp (isInsertion_flowKernel hp hr) hR (by simp) (by simp; omega) _)

omit hχ in
theorem dSum_two_nonneg : 0 ≤ dSum ε g lam R (flowKernel ε r) 2 (wOne 2) := dSum_nonneg hp hR hr one_le_two (wOne_nonneg 2)

theorem insertedMassLoop_nonneg : 0 ≤ insertedMassLoop ε g lam R r := by
  rw [insertedMassLoop_eq]
  exact mul_nonneg (div_nonneg (FlowSeries.flowFactor_pos ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hR).le (mul_nonneg zero_le_two (insertedChi_pos hp hR hχ hr).le))
    (dSum_nonneg hp hR hr one_le_two (wKer_nonneg R))

/-- `ι_R ≤ C g_R (∑ V₂') χ_R/(χ_R' ∑ V₂)`. -/
theorem insertedMassLoop_le {D M : ℝ} (hD : 0 ≤ D) (hK : ∀ x, smoothingKernel R x ≤ D / R ^ 3) (hM : cutChi ε g lam R ≤ M * R ^ alphaExp ε) (hs : Slow ε g lam R)
    (hV : 0 < rSum (cutLaw ε g lam R 0) 2 (wOne 2)) :
    insertedMassLoop ε g lam R r ≤ 6 * D * M ^ 2 * runningCoupling ε g lam R *
      (dSum ε g lam R (flowKernel ε r) 2 (wOne 2) * cutChi ε g lam R / (dSum ε g lam R (flowKernel ε r) 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 2 (wOne 2))) := by
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have hX' := insertedChi_pos hp hR hχ hr
  have hX := (shapeSeries ε g lam R hp hR hχ).chi_pos
  have ht : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  have hF := FlowSeries.flowFactor_pos (ε := ε) ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hR
  have h1 : dSum ε g lam R (flowKernel ε r) 2 (wKer R) ≤ D / R ^ 3 * dSum ε g lam R (flowKernel ε r) 2 (wOne 2) := by
    rw [dSum, dSum, ← tsum_mul_left]
    refine (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_wKer R)).1.tsum_le_tsum (fun x => ?_)
      ((hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_one 2)).1.mul_left _)
    rw [wOne, one_mul]
    exact mul_le_mul_of_nonneg_right (hK _) (insertedCumulant_nonneg hp hQ hR (by simp; decide) (by simp) _)
  have hV' := dSum_two_nonneg hp hR hr
  rw [insertedMassLoop_eq]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [insertedChi_eq hp hQ hd hR hχ] at hX' ⊢
  rw [scalar_iota hX.ne' hV.ne' hR.ne' ht.ne' hX'.ne', ← coupling_eq' hR, mass_eq]
  have h2 : cutChi ε g lam R / R ^ alphaExp ε ≤ M := (div_le_iff₀ ht).2 hM
  have h3 : (cutChi ε g lam R / R ^ alphaExp ε) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : 3 * (alphaExp ε * runningMass ε g lam R) * D ≤ 6 * D := by
    have := mul_le_mul_of_nonneg_right hs.mass.2 hD
    linarith
  have h5 := hs.coupling
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h4 h3 (sq_nonneg _) (by positivity)) h5.le) (by positivity)

end Equations

end Phi44Eps.Proofs.InsertionResponse
