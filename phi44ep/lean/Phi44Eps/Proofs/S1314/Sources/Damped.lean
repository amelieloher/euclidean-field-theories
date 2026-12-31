module

public import Phi44Eps.Statements.S9.LinearEquation
public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S9.Transfer.Drift
public import Phi44Eps.Proofs.S9.Transfer.LogZControl
public import Phi44Eps.Proofs.S1314.Sources.PairJet
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Phi44Eps.Proofs.S10.LateLaw.Rotate
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S1314.Sources.AllOrders
import Phi44Eps.Proofs.S1314.Sources.Insertion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The difference of two solutions as a solution with loss

Paper `paper/phi44eps.tex`, lines 5176–5180 and 5209–5220. If `T_R` and `I_R` solve (e.therm.linear) and `ϑ_R` is a differentiable function with `R ∂_R ϑ = ϑ₁`, then `(r/R)^α (T_R - ϑ_R I_R)` solves the equation e.src.linear with the loss `ϰ = α` and the
forcing term `-(r/R)^α ϑ₁ I_R`. (The paper divides by `θ_{r,R}` instead of `(R/r)^α`; then the loss is `R ∂_R log θ_{r,R}`. With the power the loss is constant, and the ratio of the two factors varies slowly.)
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer

variable {ε : ℝ} {g : ℝ≥0∞} {lam r R₁ R : ℝ}

theorem jetNorm_combo_le (hR : 1 ≤ R) {T I : SourceJet} (hT : IsSourceJet T) {l : ℕ} (hl : 1 ≤ l) (a c : ℝ) :
    jetNorm ε R (fun l h q => a * (T l h q - c * I l h q)) l ≤ ENNReal.ofReal |a| * (jetNorm ε R T l + ENNReal.ofReal |c| * jetNorm ε R I l) := by
  rw [GrowthRate.jetNorm_mul R a fun l h q => T l h q - c * I l h q, ← GrowthRate.jetNorm_mul R c I l]
  exact mul_le_mul' le_rfl (LateFixed.formNorm_sub_le (T := jetForm ε R T l) (jetForm ε R (fun l h q => c * I l h q) l) (LateFixed.jetForm_measurable hT hl hR))

theorem isSourceJet_combo {T I : SourceJet} (hT : IsSourceJet T) (hI : IsSourceJet I) (a c : ℝ) : IsSourceJet fun l h q => a * (T l h q - c * I l h q) := by
  refine ⟨fun l hl h hh q hq σ => ?_, fun l hl h hh q hq i u v b b' hu hv => ?_, fun l hl h hh q hq q' hq' => ((hT.deriv l hl h hh q hq q' hq').sub ((hI.deriv l hl h hh q hq q' hq').const_mul c)).const_mul a⟩
  · rw [hT.symm l hl h hh q hq σ, hI.symm l hl h hh q hq σ]
  · rw [hT.linear l hl h hh q hq i u v b b' hu hv, hI.linear l hl h hh q hq i u v b b' hu hv]
    ring

theorem isLocalJet_combo {T I : SourceJet} (hT : IsLocalJet T) (hI : IsLocalJet I) (a c : ℝ) : IsLocalJet fun l h q => a * (T l h q - c * I l h q) :=
  fun ψ hψ l hl h hh q hq => ((hT ψ hψ l hl h hh q hq).sub ((hI ψ hψ l hl h hh q hq).const_mul c)).const_mul a

/-- The right side of the equation is linear, if the series converge. -/
theorem linOp_combo {Q : Site → ℝ} {W T I : SourceJet} {n : ℕ} {h : Field} {q : Fin n → Field} (h1 : Summable fun y => traceTerm Q T y n h q) (h2 : Summable fun y => traceTerm Q I y n h q)
    (h3 : ∀ J, Summable (driftTerm Q W T J h q)) (h4 : ∀ J, Summable (driftTerm Q W I J h q)) (a c : ℝ) :
    jetTrace Q (fun l h q => a * (T l h q - c * I l h q)) n h q / 2 + jetDrift Q W (fun l h q => a * (T l h q - c * I l h q)) n h q =
      a * ((jetTrace Q T n h q / 2 + jetDrift Q W T n h q) - c * (jetTrace Q I n h q / 2 + jetDrift Q W I n h q)) := by
  have e1 : jetTrace Q (fun l h q => a * (T l h q - c * I l h q)) n h q = a * (jetTrace Q T n h q - c * jetTrace Q I n h q) := by
    refine Eq.trans (tsum_congr fun y => ?_) (((h1.hasSum.sub (h2.hasSum.mul_left c)).mul_left a).tsum_eq)
    simp only [traceTerm]
    ring
  have e2 : jetDrift Q W (fun l h q => a * (T l h q - c * I l h q)) n h q = a * (jetDrift Q W T n h q - c * jetDrift Q W I n h q) := by
    rw [jetDrift_eq, jetDrift_eq, jetDrift_eq, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun J _ => ?_
    refine Eq.trans (tsum_congr fun y => ?_) (((h3 J).hasSum.sub ((h4 J).hasSum.mul_left c)).mul_left a).tsum_eq
    simp only [driftTerm]
    ring
  rw [e1, e2]
  ring

/-- The series in the equation for a solution of (e.therm.linear) converge. -/
theorem summable_of_solution (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) {C : ℝ} {Cl cl : ℕ → ℝ} (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) {T : ℝ → SourceJet} (hT : IsSourceSolution ε g lam T r R₁) (hR : R ∈ Set.Ico r R₁)
    {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    (Summable fun y => traceTerm (flowKernel ε R) (T R) y n h q) ∧ ∀ J, Summable (driftTerm (flowKernel ε R) (logZJet ε g lam R) (T R) J h q) := by
  have hr1 := hr.trans hR.1
  have hfin (n : ℕ) (hn : 1 ≤ n) : jetNorm ε R (T R) n < ⊤ := by
    obtain ⟨M, hM, h1⟩ := hT.norm_bdd n hn R hR.2
    exact (h1 R ⟨hR.1, le_rfl⟩).trans_lt hM
  have hQ (M : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ y, |flowKernel ε R y| ≤ κ * (PathPosed.siteWeight y ^ M)⁻¹ := by
    obtain ⟨κ, hκ, h1⟩ := fastFam_flowKernel ε one_pos hr1 M
    exact ⟨κ, hκ, h1 R ⟨hr1, le_rfl⟩⟩
  have hμ := lawFam_below hε hr H hR.2
  have hRR : R ∈ Set.Icc r R := ⟨hR.1, le_rfl⟩
  refine ⟨summable_trace_of_norms hε hr1 (hT.jet R hR) hfin ?_ hn hh hq, fun J => summable_drift_of_norms hε hr1 (hT.jet R hR) hfin hQ (fun m hm N => ?_) (fun m => ?_) hn hh J hq⟩
  · obtain ⟨κ, -, h1⟩ := hQ 0
    exact ⟨κ, fun y => by simpa using h1 y⟩
  · obtain ⟨C, h1⟩ := hμ.rapid m hm N
    exact ⟨C, h1 R hRR⟩
  · exact (hμ.jet R hRR).linear (m + 1) (by omega) h hh

/-- `(r/R)^α (T_R - ϑ_R I_R)`. -/
@[expose] noncomputable def damped (ε r : ℝ) (ϑ : ℝ → ℝ) (T I : ℝ → SourceJet) (R : ℝ) : SourceJet := fun l h q => (r / R) ^ alphaExp ε * (T R l h q - ϑ R * I R l h q)

/-- The forcing term. -/
@[expose] noncomputable def dampedForcing (ε r : ℝ) (ϑ₁ : ℝ → ℝ) (I : ℝ → SourceJet) (R : ℝ) : SourceJet := fun l h q => -((r / R) ^ alphaExp ε * ϑ₁ R) * I R l h q

theorem isLossSolution_damped (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) {C : ℝ} {Cl cl : ℕ → ℝ} (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) {T I : ℝ → SourceJet} (hT : IsSourceSolution ε g lam T r R₁) (hI : IsSourceSolution ε g lam I r R₁)
    {ϑ ϑ₁ : ℝ → ℝ} (hc : ContinuousOn ϑ (Set.Ico r R₁)) (hd : ∀ R ∈ Set.Ioo r R₁, HasDerivAt ϑ (R⁻¹ * ϑ₁ R) R) (hb : ∀ R₂ < R₁, ∃ B : ℝ, ∀ R ∈ Set.Icc r R₂, |ϑ₁ R| ≤ B) :
    IsLossSolution ε g lam r (ENNReal.ofReal R₁) (fun _ => alphaExp ε) (damped ε r ϑ T I) (dampedForcing ε r ϑ₁ I) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have mem {R : ℝ} (h1 : r ≤ R) (h2 : ENNReal.ofReal R < ENNReal.ofReal R₁) : R ∈ Set.Ico r R₁ := ⟨h1, lt_of_not_ge fun h => absurd h2 (not_lt.2 (ENNReal.ofReal_le_ofReal h))⟩
  have hw {R : ℝ} (hR : r ≤ R) : 0 ≤ (r / R) ^ alphaExp ε ∧ (r / R) ^ alphaExp ε ≤ 1 := by
    have hR0 := hr0.trans_le hR
    exact ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_le_one (by positivity) ((div_le_one hR0).2 hR) hα⟩
  have hwd {R : ℝ} (hR : r ≤ R) : HasDerivAt (fun S => (r / S) ^ alphaExp ε) (-(R⁻¹ * (alphaExp ε * (r / R) ^ alphaExp ε))) R := by
    have hR0 := hr0.trans_le hR
    have hq : 0 < r / R := div_pos hr0 hR0
    have h1 : HasDerivAt (fun S : ℝ => r / S) (-(r / R ^ 2)) R := by
      refine ((hasDerivAt_inv hR0.ne').const_mul r).congr_deriv ?_
      field_simp
    refine (h1.rpow_const (p := alphaExp ε) (Or.inl hq.ne')).congr_deriv ?_
    rw [Real.rpow_sub hq, Real.rpow_one]
    field_simp
  have hwc : ContinuousOn (fun S => (r / S) ^ alphaExp ε) (Set.Ico r R₁) := fun R hR => (hwd hR.1).continuousAt.continuousWithinAt
  have hSjet {R : ℝ} (hR : R ∈ Set.Ico r R₁) : IsSourceJet (dampedForcing ε r ϑ₁ I R) ∧ IsLocalJet (dampedForcing ε r ϑ₁ I R) := by
    have e : dampedForcing ε r ϑ₁ I R = fun l h q => -((r / R) ^ alphaExp ε * ϑ₁ R) * (I R l h q - 0 * I R l h q) := by
      funext l h q
      rw [zero_mul, sub_zero]
      rfl
    rw [e]
    exact ⟨isSourceJet_combo (hI.jet R hR) (hI.jet R hR) _ _, isLocalJet_combo (hI.isLocal R hR) (hI.isLocal R hR) _ _⟩
  refine ⟨continuousOn_const, fun R _ _ => by rw [sub_self, abs_zero]; norm_num, fun R h1 h2 => ⟨isSourceJet_combo (hT.jet R (mem h1 h2)) (hI.jet R (mem h1 h2)) _ _, (hSjet (mem h1 h2)).1⟩,
    fun R h1 h2 => ⟨isLocalJet_combo (hT.isLocal R (mem h1 h2)) (hI.isLocal R (mem h1 h2)) _ _, (hSjet (mem h1 h2)).2⟩, fun l hl R' hR' => ?_, fun l hl h hh q hq => ?_, fun l hl h hh q hq R hR h2 => ?_⟩
  · by_cases hrR' : r ≤ R'
    swap
    · exact ⟨0, fun R hR => absurd (hR.1.trans hR.2) hrR'⟩
    have hR'1 := (mem hrR' hR').2
    obtain ⟨MT, hMT, h1⟩ := hT.norm_bdd l hl R' hR'1
    obtain ⟨MI, hMI, h2⟩ := hI.norm_bdd l hl R' hR'1
    obtain ⟨B, hB⟩ := hb R' hR'1
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono fun R hR => ⟨hR.1, hR.2.trans_lt hR'1⟩ : ContinuousOn ϑ (Set.Icc r R'))
    set M : ℝ≥0∞ := MT + ENNReal.ofReal D * MI + ENNReal.ofReal B * MI
    have hM : M ≠ ⊤ := by finiteness
    refine ⟨M.toReal, fun R hR => ?_⟩
    rw [ENNReal.ofReal_toReal hM]
    have hw := hw hR.1
    refine ⟨(jetNorm_combo_le (hr.trans hR.1) (hT.jet R ⟨hR.1, hR.2.trans_lt hR'1⟩) hl _ _).trans ?_, ?_⟩
    · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      refine (mul_le_of_le_one_left zero_le ?_).trans (add_le_add (h1 R hR) (mul_le_mul' (ENNReal.ofReal_le_ofReal (hD R hR)) (h2 R hR)))
      rw [abs_of_nonneg hw.1]
      exact ENNReal.ofReal_le_one.2 hw.2
    · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      change jetNorm ε R (fun l h q => -((r / R) ^ alphaExp ε * ϑ₁ R) * I R l h q) l ≤ _
      rw [GrowthRate.jetNorm_mul]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (h2 R hR)
      rw [abs_neg, abs_mul, abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (hB R hR)
  · refine ContinuousOn.mono ?_ fun R (hR : r ≤ R ∧ _) => mem hR.1 hR.2
    exact hwc.mul ((hT.continuous l hl h hh q hq).sub (hc.mul (hI.continuous l hl h hh q hq)))
  · have hR' : R ∈ Set.Ico r R₁ := mem hR.le h2
    have hRo : R ∈ Set.Ioo r R₁ := ⟨hR, hR'.2⟩
    obtain ⟨a1, a2⟩ := summable_of_solution hε hr H hT hR' hl hh hq
    obtain ⟨b1, b2⟩ := summable_of_solution hε hr H hI hR' hl hh hq
    have h3 := (hwd hR.le).mul ((hT.solves R hRo l hl h hh q hq).sub ((hd R hRo).mul (hI.solves R hRo l hl h hh q hq)))
    refine h3.congr_deriv ?_
    have h4 := linOp_combo a1 b1 a2 b2 ((r / R) ^ alphaExp ε) (ϑ R)
    change _ = R⁻¹ * (jetTrace (flowKernel ε R) (fun l h q => (r / R) ^ alphaExp ε * (T R l h q - ϑ R * I R l h q)) l h q / 2 + jetDrift (flowKernel ε R) (logZJet ε g lam R) (fun l h q => (r / R) ^ alphaExp ε * (T R l h q - ϑ R * I R l h q)) l h q
      - alphaExp ε * ((r / R) ^ alphaExp ε * (T R l h q - ϑ R * I R l h q)) + -((r / R) ^ alphaExp ε * ϑ₁ R) * I R l h q)
    rw [h4]
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring

end Phi44Eps.Proofs.SourceFlow
