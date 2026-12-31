module

public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Flow
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Pairs
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.System
public import Phi44Eps.Proofs.S8.Response.Instance
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Equations
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Inputs
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Tree
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives

/-!
# The transforms satisfy the wave system

Paper `paper/phi44eps.tex`, lines 5075–5107. On an interval on which the law is weak, and for every momentum in `[-π,π]³`, the transforms satisfy the equations and inequalities of `WaveSystem` with a constant
that depends on `C_w` only.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

/-- The wave system of the insertion at the length `r`, at the momentum `p`. -/
@[expose] def SumWaveSystem (ε : ℝ) (g : ℝ≥0∞) (lam r R B : ℝ) (p : Space) : Prop :=
  WaveSystem (cutChi ε g lam) (fun S => dSum ε g lam S (flowKernel ε r) 1 (wOne 1)) (fun S => rSum (cutLaw ε g lam S 0) 2 (wOne 2))
    (fun S => rSum (cutLaw ε g lam S 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p)) (fun S => dSum ε g lam S (flowKernel ε r) 1 (wave (0 : Fin 2) (1 : Fin 2) p))
    (fun S => rSum (cutLaw ε g lam S 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p)) (fun S => dSum ε g lam S (flowKernel ε r) 2 (wave (2 : Fin 4) (3 : Fin 4) p))
    (fun S => alphaExp ε * cutMass ε S) (fun S => symbol S p) (massLoop ε g lam) (couplingLoop ε g lam) (fun S => insertedMassLoop ε g lam S r) (runningCoupling ε g lam)
    (fun S => ε + 4 * massLoop ε g lam S - couplingLoop ε g lam S)
    (fun S => alphaExp ε * cutMass ε S * rSum (cutLaw ε g lam S 0) 2 (lift 1 S (wave (0 : Fin 2) (1 : Fin 2) p)))
    (fun S => alphaExp ε * cutMass ε S * dSum ε g lam S (flowKernel ε r) 2 (lift 1 S (wave (0 : Fin 2) (1 : Fin 2) p)))
    (fun S => alphaExp ε * cutMass ε S * dSum ε g lam S (flowKernel ε r) 3 (lift 2 S (wave (2 : Fin 4) (3 : Fin 4) p))) r R ‖p‖ B

/-- `q V sup K_S ≤ 11 D M² g X`. -/
private theorem scalar_key {t S X V D M q : ℝ} (ht : 0 < t) (hS : 0 < S) (hX : 0 < X) (hD : 0 ≤ D) (hM : X ≤ M * t) (hV : 0 < V) (hq : q * X ≤ 17 / 10) (hq0 : 0 < q) :
    q * (D / S ^ 3) * V ≤ 11 * D * M ^ 2 * (t ^ 2 / S ^ 3 / (6 * X ^ 4) * V * X) := by
  have h2 : (X / t) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ht).2 hM) 2
  have h3 : 6 * (q * X) * (X / t) ^ 2 ≤ 11 * M ^ 2 := by nlinarith [mul_pos hq0 hX, sq_nonneg (X / t)]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ D * (t ^ 2 / S ^ 3 / (6 * X ^ 4) * V * X) by positivity)
  calc _ = 6 * (q * X) * (X / t) ^ 2 * (D * (t ^ 2 / S ^ 3 / (6 * X ^ 4) * V * X)) := by field_simp
    _ ≤ _ := h4
    _ = _ := by ring

/-- `q u/(χ R³) ≤ C g`, uniformly in the weak region. -/
theorem exists_key : ∃ N ≥ (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 0 < R → 0 < cutChi ε g lam R → |runningMass ε g lam R - 1| ≤ 1 / 10 →
    Slow ε g lam R → 0 < rSum (cutLaw ε g lam R 0) 2 (wOne 2) →
    alphaExp ε * cutMass ε R * (1 / R ^ 3) * rSum (cutLaw ε g lam R 0) 2 (wOne 2) ≤ N * (runningCoupling ε g lam R * cutChi ε g lam R) := by
  obtain ⟨_, _, M, hM, hχb⟩ := exists_chi_bounds
  refine ⟨11 * 1 * M ^ 2, by positivity, fun ε g lam R hp hR hX hy hs hV => ?_⟩
  rw [coupling_eq' hR]
  refine scalar_key (Real.rpow_pos_of_pos hR _) hR hX zero_le_one (hχb ε g lam R hp hR hy).2 hV ?_ (FlowSeries.flowFactor_pos ⟨hp.1, hp.2.1.trans (by norm_num)⟩ hR)
  rw [mass_eq]
  exact hs.mass.2

theorem exists_waveSystem {Cw C₀ : ℝ} (hCw : 0 ≤ Cw) (hC₀ : 0 ≤ C₀) : ∃ B ≥ (1 : ℝ), ∃ η > (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ), IsFlowParam ε g lam → ε < 1 / 100 → 1 ≤ r → r ≤ R →
    (∀ S ∈ Icc r R, InRegion Cw η ε g lam S) → (∀ S ∈ Icc r R, massLoop ε g lam S ≤ C₀ * runningCoupling ε g lam S ∧ couplingLoop ε g lam S ≤ C₀ * runningCoupling ε g lam S) →
    ∀ p ∈ brillouinZone, SumWaveSystem ε g lam r R B p := by
  obtain ⟨A, hA, C, hC, η, hη, hsys⟩ := exists_system hCw
  obtain ⟨D, hD, hK⟩ := exists_kernel_le
  obtain ⟨_, _, M, hM, hχb⟩ := exists_chi_bounds
  set N := 11 * D * M ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have hAN : 0 ≤ A * N := mul_nonneg hA hN0
  obtain ⟨B, hBe⟩ : ∃ B, B = 4 + 5 * A + 54 * (A * N) + 102 * N + C₀ + 8 * C + Cw := ⟨_, rfl⟩
  refine ⟨B, by linarith, η, hη, fun ε g lam r R hp hε hr1 hrR hw hl p hpz => ?_⟩
  obtain ⟨hS, hV⟩ := hsys ε g lam r R hp hr1 hrR hw
  have hr : 0 < r := one_pos.trans_le hr1
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have h0 (S : ℝ) (hS : S ∈ Icc r R) : 0 < S := hr.trans_le hS.1
  have hker (S : ℝ) (hS : S ∈ Icc r R) := hK S (hr1.trans hS.1)
  have hX (S : ℝ) (hS' : S ∈ Icc r R) : 0 < cutChi ε g lam S := (hS.pos S hS').1
  have hY (S : ℝ) (hS' : S ∈ Icc r R) : 0 < dSum ε g lam S (flowKernel ε r) 1 (wOne 1) := (hS.pos S hS').2.1
  have hq (S : ℝ) (hS : S ∈ Icc r R) : 0 < alphaExp ε * cutMass ε S := FlowSeries.flowFactor_pos ⟨hp.1, hp.2.1.trans (by norm_num)⟩ (h0 S hS)
  have hg (S : ℝ) (hS : S ∈ Icc r R) := (hw S hS).slow.coupling
  have hkey (S : ℝ) (hS' : S ∈ Icc r R) : alphaExp ε * cutMass ε S * (D / S ^ 3) * rSum (cutLaw ε g lam S 0) 2 (wOne 2) ≤ N * (runningCoupling ε g lam S * cutChi ε g lam S) := by
    rw [coupling_eq' (h0 S hS')]
    exact scalar_key (Real.rpow_pos_of_pos (h0 S hS') _) (h0 S hS') (hX S hS') hD.le (hχb ε g lam S hp (h0 S hS') (hw S hS').strip).2 (hV S hS').1 (hS.mass S hS').2 (hq S hS')
  constructor
  case hr => exact hr
  case hP => exact norm_nonneg p
  case hB => linarith
  case pos => exact fun S hS => ⟨hX S hS, hY S hS, (hV S hS).1, hg S hS, hq S hS⟩
  case mass => exact hS.mass
  case loops => exact fun S hS' => ⟨(hw S hS').slow.massLoop.1, (hw S hS').slow.couplingLoop.1, (hw S hS').slow.couplingLoop.2,
    insertedMassLoop_nonneg hp (h0 S hS') (hw S hS').finite hr, (hS.iota_le hrR S hS').2⟩
  case small =>
    intro S hS'
    have h1 := (hg S hS').le
    refine ⟨(hl S hS').1.trans (mul_le_mul_of_nonneg_right (by linarith) h1), (hl S hS').2.trans (mul_le_mul_of_nonneg_right (by linarith) h1), ?_⟩
    refine ((hV S hS').2.trans (mul_le_mul_of_nonneg_left (hS.iota_le hrR S hS').1 (mul_nonneg hC h1))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) h1
  case rate =>
    intro S hS'
    have h1 := (hw S hS').slow
    exact abs_le.2 ⟨by linarith [h1.massLoop.1, h1.couplingLoop.2, hp.1], by linarith [h1.massLoop.2, h1.couplingLoop.1]⟩
  case symbol =>
    intro S _
    rw [abs_of_pos (symbol_pos S p)]
    exact ⟨symbol_le_one S p, (symbol_mul_sq_le S hpz).trans (by linarith)⟩
  case dX => exact hS.dX
  case dY => exact hS.dX'
  case dV => exact hS.dV
  case dg => exact fun S hS => (runningEquations ε g lam S hp (h0 S hS) (hw S hS).finite).2.2.2.2.2.2
  case dG => exact fun S hS => flow_G hp (h0 S hS) (hw S hS).finite p
  case dH => exact fun S hS => flow_H hp hQ hd (h0 S hS) (hw S hS).finite p
  case db =>
    intro S hS
    have h := flow_b hp hQ hd (h0 S hS) (hw S hS).finite p
    rwa [← cutChi_eq hp (h0 S hS)] at h
  case bG =>
    intro S hS'
    have h := abs_G_le hp (h0 S hS') (hw S hS').finite p
    rw [← cutChi_eq hp (h0 S hS')] at h
    refine ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left (hS.bM S hS') (by positivity)).trans ?_)⟩
    have h2 := mul_le_mul_of_nonneg_right (show A / 2 ≤ B by linarith) (mul_nonneg (sq_nonneg (S * ‖p‖)) (hX S hS').le)
    linarith
  case bH =>
    intro S hS'
    have h := abs_H_le hp (h0 S hS') (hw S hS').finite hr p
    refine ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left (hS.bound_dist hrR S hS') (by positivity)).trans ?_)⟩
    have h2 := mul_le_mul_of_nonneg_right (show (4 * A + 1) / 2 ≤ B by linarith) (mul_nonneg (sq_nonneg (S * ‖p‖)) (hY S hS').le)
    linarith
  case bs =>
    intro S hS'
    have h := abs_s_le hp (h0 S hS') (hw S hS').finite (hker S hS') p
    have h1 := (hq S hS').le
    have e := massLoop_eq (hX S hS')
    refine ⟨?_, ?_⟩
    · rw [e, abs_mul, abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_left h.1 h1
    · rw [e, ← mul_sub, abs_mul, abs_of_nonneg h1]
      have hs := h0 S hS'
      refine (mul_le_mul_of_nonneg_left (h.2.trans (mul_le_mul_of_nonneg_left (hS.bD S hS') (by positivity))) h1).trans ?_
      have h3 := mul_le_mul_of_nonneg_left (hkey S hS') (show 0 ≤ A / 2 * (S * ‖p‖) ^ 2 by positivity)
      have h4 := mul_le_mul_of_nonneg_right (show A * N / 2 ≤ B by linarith) (mul_nonneg (sq_nonneg (S * ‖p‖)) (mul_pos (hg S hS') (hX S hS')).le)
      linarith
  case bs' =>
    intro S hS'
    have h := abs_s'_sub_le hp (h0 S hS') (hw S hS').finite hr (hker S hS') p
    have h1 := (hq S hS').le
    have hY' := hY S hS'
    have e := iota_eq (ε := ε) (g := g) (lam := lam) (R := S) (r := r) (by rwa [insertedChi_eq hp hQ hd (h0 S hS') (hw S hS').finite])
    rw [insertedChi_eq hp hQ hd (h0 S hS') (hw S hS').finite] at e
    rw [e, ← mul_sub, abs_mul, abs_of_nonneg h1]
    have hs := h0 S hS'
    have hx := hX S hS'
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hS.bound_two_dist hrR S hS') (by positivity))) h1).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (hkey S hS') (show 0 ≤ (46 * A + 2) / 2 * (S * ‖p‖) ^ 2 * (dSum ε g lam S (flowKernel ε r) 1 (wOne 1) / cutChi ε g lam S) by positivity)
    have h4 := mul_le_mul_of_nonneg_right (show (46 * (A * N) + 2 * N) / 2 ≤ B by linarith) (mul_nonneg (sq_nonneg (S * ‖p‖)) (mul_pos (hg S hS') hY').le)
    refine (le_of_eq ?_).trans (h3.trans ((le_of_eq ?_).trans (h4.trans_eq (mul_assoc _ _ _).symm)))
    · ring
    · field_simp
  case bt' =>
    intro S hS'
    have h := abs_t'_le hp (h0 S hS') (hw S hS').finite hr (hker S hS') p
    have h1 := (hq S hS').le
    have hs := h0 S hS'
    have hx := hX S hS'
    have hY' := hY S hS'
    have hv := (hV S hS').1
    rw [abs_mul, abs_of_nonneg h1]
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hS.bound_three hrR S hS') (by positivity))) h1).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (hkey S hS')
      (show 0 ≤ (8 * A + 100) * (dSum ε g lam S (flowKernel ε r) 1 (wOne 1) * rSum (cutLaw ε g lam S 0) 2 (wOne 2) / (cutChi ε g lam S * cutChi ε g lam S)) by positivity)
    have h4 := mul_le_mul_of_nonneg_right (show 8 * (A * N) + 100 * N ≤ B by linarith)
      (mul_nonneg (hg S hS').le (show 0 ≤ dSum ε g lam S (flowKernel ε r) 1 (wOne 1) * rSum (cutLaw ε g lam S 0) 2 (wOne 2) / cutChi ε g lam S by positivity))
    refine (le_of_eq ?_).trans (h3.trans ((le_of_eq ?_).trans (h4.trans_eq (mul_assoc _ _ _).symm)))
    · ring
    · field_simp
  case bb => exact fun S hS' => (abs_b_le hp (h0 S hS') (hw S hS').finite hr p).trans (hS.bound_two hrR S hS')
  case ba =>
    intro S hS'
    refine (tree_bound hCw hp (h0 S hS') (hw S hS').finite (hw S hS').bounds p).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (h0 S hS').le (norm_nonneg p))) (mul_pos (hg S hS') (hV S hS').1).le

end Phi44Eps.Proofs.ResponseWave
