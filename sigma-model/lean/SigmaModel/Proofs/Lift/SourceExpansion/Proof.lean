module

public import SigmaModel.Statements.Lift.Expansion
import SigmaModel.Proofs.Lift.SourceExpansion.StepAnalytic
import SigmaModel.Proofs.Lift.Flat.Action
import SigmaModel.Proofs.Lift.UncutEquivariance.Action
import SigmaModel.Proofs.Tools.Chain.Scales

/-!
# LiftSourceExpansion (L4028–L4042)

Differentiate the flat action in the common chart, cancel the singular term by
the normal equations, and localize the quadratic and cubic source coefficients.
-/

public section

open Classical Filter
open scoped Topology

namespace SigmaModel

open Bg LiftSource

theorem LiftSourceExpansion.proof : LiftSourceExpansion.Stmt := by
  intro n hn φ A F L _ hL σpoly Bpoly d hσ hBpoly
  obtain ⟨aU, CU, haU, hCU, eU, hflat⟩ :=
    LiftFlatAction.proof n hn φ A F L hL σpoly Bpoly d hσ hBpoly
  obtain ⟨r, M, hr, hM, hkernel⟩ := stepKernel_estimates A F L
  let a := min aU r / 16
  have ha : 0 < a := div_pos (lt_min haU hr) (by norm_num)
  have h16 : 16 * a = min aU r := by dsimp [a]; ring
  have haU' : 16 * a ≤ aU := h16.le.trans (min_le_left _ _)
  have har : 16 * a ≤ r := h16.le.trans (min_le_right _ _)
  obtain ⟨B, hB, hker⟩ := hkernel (16 * a) (by positivity) har
  let N := ((n : ℝ) + 1) ^ 3 * B
  let J := ((n : ℝ) + 1) * (1 + Real.exp (a * L))
  let S := (n : ℝ) * (1 + Real.exp (a * L)) * DriftHighPrediction.latticeExpSum a
  let T := Real.exp (2 * a * L) * DriftHighPrediction.latticeExpSum a
  let C := 1 + |2 * J ^ 2 * (N * 2 * B * S) +
    2 * J ^ 3 * (N * 2 * B * S + N * 4 * CU * T)|
  refine ⟨a, C, ha, by dsimp [C]; positivity, max eU 2016, ?_⟩
  intro Cjet
  obtain ⟨KU, bU, hKU, hbU, hU⟩ := hflat Cjet
  obtain ⟨K, bS, hK, hbS, hsource⟩ :=
    step_source_analytic n L B CU hB hCU.le eU KU hKU
  obtain ⟨bT, htail⟩ := eventually_atTop.mp
    (Tools.eventually_rpow_mul_exp_log_le_inv hr (by positivity : 0 < 2 * M) 0 2
      (show 2 ≤ 6 by decide))
  refine ⟨K, max bU (max bS (max bT (Real.exp 2))), hK,
    hbU.trans_le (le_max_left _ _), ?_⟩
  intro D hb hlocal e α
  have hbU' : bU ≤ D.strength := (le_max_left _ _).trans hb
  have hbS' : bS ≤ D.strength := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbT' : bT ≤ D.strength := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hb2 : Real.exp 2 ≤ D.strength := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hbpos := (Real.exp_pos _).trans_le hb2
  have hb1 : 1 ≤ D.strength :=
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hb2
  have hs : 2 ≤ Real.log D.strength := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos _) hb2
  let ε := 2 * M * Real.exp (-r * Real.log D.strength ^ 6)
  have hε : ε ≤ spinNoise D.strength ^ 4 := by
    have ht := htail D.strength hbT'
    rw [Real.rpow_zero, mul_one, Real.rpow_neg hbpos.le,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at ht
    change ε ≤ _ at ht
    rw [show spinNoise D.strength ^ 4 = (spinNoise D.strength ^ 2) ^ 2 by
      rw [← pow_mul], LiftFlat.spinNoise_sq hbpos.le, inv_pow]
    exact ht
  have hker' := hker D φ hlocal.1 hlocal.2.1 hlocal.2.2.1 hlocal.2.2.2.1
  obtain ⟨U, hUb, hδ⟩ := hU D hbU' hlocal e
  have hweight (x : Fine D) (j : stepLabel D) :
      D.polyWeight (16 * a) (D.chart.parent x) j ≤ D.polyWeight aU (D.chart.parent x) j := by
    rw [weight_eq D hlocal.2.1 hlocal.1, weight_eq D hlocal.2.1 hlocal.1]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haU'
      (sourceDist_nonneg _ _ _ _ _))
  have hU' (x : Fine D) : (U x).totalDegree ≤ 4 ∧
      liftPolyNorm (D.polyWeight (16 * a) (D.chart.parent x)) (U x) ≤ CU := by
    refine ⟨(hUb x).1, (LiftFlat.polyNorm_mono ?_ (hweight x) _).trans (hUb x).2⟩
    intro j
    rw [weight_eq D hlocal.2.1 hlocal.1]
    positivity
  have hU₀ (x : Fine D) : (U x).totalDegree ≤ 4 ∧
      liftPolyNorm (fun _ => 1) (U x) ≤ CU := by
    refine ⟨(hUb x).1, (LiftFlat.polyNorm_mono (fun _ => zero_le_one) ?_ _).trans (hU' x).2⟩
    intro j
    rw [weight_eq D hlocal.2.1 hlocal.1]
    exact Real.one_le_exp (mul_nonneg (by positivity) (sourceDist_nonneg _ _ _ _ _))
  obtain ⟨f, hf, htrace⟩ := LiftUncut.joint_extension D hn hlocal.2.1 hlocal.2.2.1
    hlocal.2.2.2.2.1 hlocal.2.2.2.2.2.2.1 (by linarith) hb1
  let f₀ := centeredPoly e D.chart.parent (rawSource₀ D e α)
  let f₁ := centeredPoly e D.chart.parent (rawSource₁ D e α U)
  obtain ⟨hd₀, hd₁⟩ := rawSource_degrees D e α U fun x => (hUb x).1
  refine ⟨f₀, f₁, (centeredPoly_degree _ _ _).trans hd₀,
    (centeredPoly_degree _ _ _).trans hd₁, ?_, ?_⟩
  · have hh := source_coefficients D hlocal.2.1 hlocal.1 ha hB hCU.le hker' e α
      (plane_norm_le α.2) U hU'
    exact hh.trans ((le_abs_self _).trans (by dsimp [C]; linarith only []))
  · exact hsource D hbS' (16 * a) ε (by positivity) hε hker' e α U hU₀ hδ f hf htrace

end SigmaModel
