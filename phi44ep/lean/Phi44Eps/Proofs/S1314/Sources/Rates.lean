module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Coupling.Bounds
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S8.Response.Barrier
import Phi44Eps.Proofs.S8.Response.Main
import Phi44Eps.Proofs.S8.Response.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The rates of the response and of the coupling

Paper `paper/phi44eps.tex`, lines 5176–5180: "`R ∂_R log θ_{r,R} = α y_R + ρ_R - ι_R`", which differs from `α` by a small quantity, and the coupling varies slowly. `RateData η c C` collects these facts for a small `η` that is fixed before the constants of
the weak region; `c` and `C` do not depend on `η`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

/-- `R ∂_R log θ_{r,R}` (e.crit.theta). -/
@[expose] noncomputable def responseRate (ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ) : ℝ := alphaExp ε * runningMass ε g lam R + massLoop ε g lam R - insertedMassLoop ε g lam R r

/-- The rates at the length `R`. -/
structure RateData (η c C ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ) : Prop where
  param : IsFlowParam ε g lam
  one_le : 1 ≤ r
  le : r ≤ R
  chi : cutSusceptibility ε g lam R < ⊤
  coupling_pos : 0 < runningCoupling ε g lam R
  coupling_le : runningCoupling ε g lam R ≤ η
  coupling_rate : ∃ v, |v| ≤ η ∧ HasDerivAt (fun S => Real.log (runningCoupling ε g lam S)) (R⁻¹ * v) R
  chi_pos : 0 < cutChi ε g lam R
  chi_ge : c * R ^ alphaExp ε ≤ cutChi ε g lam R
  chi_le : cutChi ε g lam R ≤ C * R ^ alphaExp ε
  chi_rate : HasDerivAt (cutChi ε g lam) (R⁻¹ * ((alphaExp ε * runningMass ε g lam R - massLoop ε g lam R) * cutChi ε g lam R)) R
  response_pos : 0 < response ε g lam R r
  response_rate : HasDerivAt (fun S => Real.log (response ε g lam S r)) (R⁻¹ * responseRate ε g lam r R) R
  rate_le : |responseRate ε g lam r R - alphaExp ε| ≤ η
  iota_nonneg : 0 ≤ insertedMassLoop ε g lam R r
  iota_le : insertedMassLoop ε g lam R r ≤ η

theorem exists_rates : ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ η > (0 : ℝ), ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    ∀ r R₁ : ℝ, K.Rstar ≤ r → r < R₁ → WeakOn K ε g lam (Ico K.Rstar R₁) →
      (c ≤ response ε g lam r r ∧ response ε g lam r r ≤ C) ∧ ∀ R ∈ Ico r R₁, RateData η c C ε g lam r R := by
  filter_upwards [insertionGrowth] with Cw ⟨c₁, hc₁, C₁, k1⟩
  obtain ⟨r₂, hr₂, _, -, C₂, k2⟩ := couplingEquationBounds Cw
  obtain ⟨m, hm, M, hM, k3⟩ := InsertionResponse.exists_chi_bounds
  refine ⟨min c₁ m, lt_min hc₁ hm, max C₁ M, fun η hη => ?_⟩
  refine (k1.and (forStaticConstants_bounds Cw (δ₀ := min (1 / 10) (η / 8)) (by positivity) (G := fun _ => min η (min (η / (8 * (|C₂| + 1))) (η / (8 * (|C₁| + 1))))) (fun _ _ => by positivity) fun _ _ => r₂)).mono ?_
  rintro K hCw ⟨⟨ε₁, hε₁, k1⟩, ⟨hδ, hδ'⟩, ⟨hgw, hgw'⟩, hR2⟩
  refine ⟨min ε₁ (min (1 / 10) (η / 8)), by positivity, fun ε h0 hε g lam hgb r R₁ hr hrR hw => ?_⟩
  have e1 : ε < ε₁ := hε.trans_le (min_le_left _ _)
  have e2 : ε ≤ 1 / 10 := (hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have e3 : ε ≤ η / 8 := (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have d1 : K.δ ≤ 1 / 10 := hδ'.trans (min_le_left _ _)
  have d2 : K.δ ≤ η / 8 := hδ'.trans (min_le_right _ _)
  have g1 : K.gw ≤ η := hgw'.trans (min_le_left _ _)
  have g2 : K.gw ≤ η / (8 * (|C₂| + 1)) := hgw'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g3 : K.gw ≤ η / (8 * (|C₁| + 1)) := hgw'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp : IsFlowParam ε g lam := ⟨h0, e2, hgb⟩
  have hr1 : 1 ≤ r := (hr₂.le.trans hR2).trans hr
  have small {A : ℝ} (h : K.gw ≤ η / (8 * (|A| + 1))) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ K.gw) : A * u ≤ η / 8 := by
    have h1 := hu'.trans h
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [mul_le_mul_of_nonneg_right (le_abs_self A) hu]
  have hweak (R : ℝ) (hR : R ∈ Ico r R₁) : WeakOn K ε g lam (Icc r R) := fun u hu => hw u ⟨hr.trans hu.1, hu.2.trans_lt hR.2⟩
  refine ⟨?_, fun R hR => ?_⟩
  · have h1 := (k1 ε h0 e1 g lam hgb r r hr le_rfl (hweak r ⟨le_rfl, hrR⟩)).1
    exact ⟨(min_le_left _ _).trans h1.1, h1.2.trans (le_max_left _ _)⟩
  · have hR0 : 0 < R := one_pos.trans_le (hr1.trans hR.1)
    have hself := hw R ⟨hr.trans hR.1, hR.2⟩
    obtain ⟨j1, j2, j3, j4, j5, -⟩ := (k1 ε h0 e1 g lam hgb r R hr hR.1 (hweak R hR)).2 R ⟨hR.1, le_rfl⟩
    obtain ⟨i1, -, -, i2, i3, i4, i5, -⟩ := k2 K hCw hδ d1 hgw ε g lam R hp (hR2.trans (hr.trans hR.1)) hself
    have E := runningEquations ε g lam R hp hR0 hself.chi_lt_top
    have X := k3 ε g lam R hp hR0 (hself.mass.trans d1)
    have t : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR0 _
    have s1 := small g2 i1.le hself.coupling
    have s2 := small g3 i1.le hself.coupling
    have hθ : 0 < response ε g lam R r := div_pos j2 j1.chi_pos
    have hy := abs_le.1 (hself.mass.trans d2)
    refine {
      param := hp
      one_le := hr1
      le := hR.1
      chi := hself.chi_lt_top
      coupling_pos := i1
      coupling_le := hself.coupling.trans g1
      coupling_rate := ⟨ε + 4 * massLoop ε g lam R - couplingLoop ε g lam R, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      chi_pos := j1.chi_pos
      chi_ge := (mul_le_mul_of_nonneg_right (min_le_right _ _) t.le).trans X.1
      chi_le := X.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) t.le)
      chi_rate := E.2.2.2.2.1
      response_pos := hθ
      response_rate := j3
      rate_le := ?_
      iota_nonneg := j4
      iota_le := by linarith }
    · refine (HasDerivAt.log E.2.2.2.2.2.2 i1.ne').congr_deriv ?_
      field_simp
    · have hα : 0 ≤ alphaExp ε ∧ alphaExp ε ≤ 2 := by constructor <;> unfold alphaExp <;> linarith
      have h1 : |alphaExp ε * (runningMass ε g lam R - 1)| ≤ 2 * (η / 8) := by
        rw [abs_mul, abs_of_nonneg hα.1]
        exact mul_le_mul hα.2 (hself.mass.trans d2) (abs_nonneg _) (by norm_num)
      have h2 := abs_le.1 h1
      rw [responseRate]
      exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A function whose logarithmic rate is at most `η` grows at most like `(R/r)^η`. -/
theorem le_rpow_of_rate {F v : ℝ → ℝ} {r R η : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hF : ∀ S ∈ Icc r R, 0 < F S) (hd : ∀ S ∈ Icc r R, HasDerivAt (fun S => Real.log (F S)) (S⁻¹ * v S) S) (hv : ∀ S ∈ Icc r R, v S ≤ η) :
    F R ≤ (R / r) ^ η * F r := by
  have hR := hr.trans_le hrR
  have hq : 0 < R / r := div_pos hR hr
  have h2 : MonotoneOn (fun t => η * Real.log t - Real.log (F t)) (Icc r R) := by
    have h3 (S : ℝ) (hS : S ∈ Icc r R) : HasDerivAt (fun t => η * Real.log t - Real.log (F t)) (η * S⁻¹ - S⁻¹ * v S) S := ((Real.hasDerivAt_log (hr.trans_le hS.1).ne').const_mul η).sub (hd S hS)
    refine monotoneOn_of_deriv_nonneg (convex_Icc r R) (fun S hS => (h3 S hS).continuousAt.continuousWithinAt) (fun S hS => (h3 S (interior_subset hS)).differentiableAt.differentiableWithinAt) fun S hS => ?_
    have hS' := interior_subset hS
    rw [(h3 S hS').deriv, mul_comm η, ← mul_sub]
    exact mul_nonneg (inv_nonneg.2 (hr.trans_le hS'.1).le) (sub_nonneg.2 (hv S hS'))
  have h4 := h2 ⟨le_rfl, hrR⟩ ⟨hrR, le_rfl⟩ hrR
  dsimp only at h4
  rw [Real.rpow_def_of_pos hq, ← Real.log_le_log_iff (hF R ⟨hrR, le_rfl⟩) (mul_pos (Real.exp_pos _) (hF r ⟨le_rfl, hrR⟩)), Real.log_mul (Real.exp_pos _).ne' (hF r ⟨le_rfl, hrR⟩).ne', Real.log_exp, Real.log_div hR.ne' hr.ne']
  linarith

end Phi44Eps.Proofs.SourceFlow
