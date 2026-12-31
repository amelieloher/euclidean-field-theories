module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Statements.S9.Amplitude
public import Phi44Eps.Proofs.S1314.Sources.Smear
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S9.LinearLoss.MixedRows
import Phi44Eps.Proofs.S9.Tangent.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The kernel of the flow as a sum of products of smooth functions

Paper `paper/phi44eps.tex`, lines 5186–5190. By the semigroup property at the length `R/√2`, `Q_R(y-z) = κ ∑_w q_w(y) q_w(z)`, where `q_w` is in units of `R` a function whose derivatives of order at most two decay exponentially around `w/R`, and
`κ ≤ C R^α` (`exists_kernel_frame`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceFlow

open LinearLoss KernelNorm

private theorem semigroup {m M : ℝ} (hm : 2 * m ^ 2 = M ^ 2) (z z' : Site) : HasSum (fun y => smoothingKernel m (z - y) * smoothingKernel m (z' - y)) (smoothingKernel M (z - z')) := by
  have h := Kernels.hasSum_heatKernel_mul (s := m ^ 2) (t := m ^ 2) (sq_nonneg m) (z - z')
  rw [show m ^ 2 + m ^ 2 = M ^ 2 by linarith] at h
  refine ((Equiv.subRight z').hasSum_iff.2 h).congr_fun fun y => ?_
  simp only [Function.comp_apply, Equiv.subRight_apply]
  change _ = smoothingKernel m (y - z') * smoothingKernel m (z - z' - (y - z'))
  rw [← FlowRunning.smoothingKernel_neg m (y - z'), neg_sub, sub_sub_sub_cancel_right, mul_comm]

private theorem cutMass_eq (ε r : ℝ) : cutMass ε r = r ^ (-alphaExp ε) * cutMass ε 1 := by
  rw [cutMass, cutMass, Real.one_rpow, mul_one_div]

/-- A dilation by a factor of at least one. -/
private theorem hasJet_dilate {u : Space → ℝ} (hu : ContDiff ℝ 2 u) {t c A : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ c) {z : Space} (h : HasJet A u (t • z)) : HasJet (c * t ^ 2 * A) (fun y => c * u (t • y)) z := by
  intro k hk
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hc1 : ContDiff ℝ 2 fun y : Space => u (t • y) := hu.comp (contDiff_id.const_smul t)
  have e : (fun y => c * u (t • y)) = c • fun y => u (t • y) := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hc1.of_le hk').contDiffAt, iteratedFDeriv_comp_const_smul t (hu.of_le hk'), norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hc, Real.norm_of_nonneg (by linarith), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ ht hk) (h k hk) (norm_nonneg _) (by positivity)) hc

theorem exists_kernel_frame : ∃ K : ℝ, 0 < K ∧ ∀ {ε R : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → 2 ≤ R → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ K * R ^ alphaExp ε ∧ ∃ φ : Site → Space → ℝ,
    (∀ w, ContDiff ℝ 2 (φ w) ∧ ∀ z, HasJet (K * R ^ (-((3 + alphaExp ε) / 2)) * Real.exp (-‖scaledSite R w - z‖)) (φ w) z) ∧
    ∀ y z, HasSum (fun w => κ * (unitSource ε R (φ w) y * unitSource ε R (φ w) z)) (flowKernel ε R (y - z)) := by
  obtain ⟨C, hC, hrow⟩ := exists_heatRow_extension
  obtain ⟨c, hc, D, hD⟩ := InsertionMass.exists_cutMass_bounds le_rfl
  have hD0 : 0 < D := hc.trans_le ((hD 0 ⟨le_rfl, by norm_num⟩).1.trans (hD 0 ⟨le_rfl, by norm_num⟩).2)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have h3 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨D / c ^ 2 + 1000 * C, by positivity, fun {ε R} hε hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (3 + alphaExp ε) / 2 := ⟨_, rfl⟩
  have ha0 : 1 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have ha1 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 3 := by rw [hs]; linarith
  obtain ⟨m, hm⟩ : ∃ m, m = R / √2 := ⟨_, rfl⟩
  have hRm : R = √2 * m := by rw [hm]; field_simp
  have hm1 : 1 ≤ m := by
    rw [hm, le_div_iff₀ h0]
    linarith
  have hm0 : 0 < m := by linarith
  have hmR : m ≤ R := by rw [hRm]; exact le_mul_of_one_le_left hm0.le h1
  have hm2 : 2 * m ^ 2 = R ^ 2 := by rw [hRm, mul_pow, h2]
  have hd1 := hD ε hε
  have hmp : 0 < m ^ (-alphaExp ε) := Real.rpow_pos_of_pos hm0 _
  have hd0 : 0 < cutMass ε m := by
    rw [cutMass_eq]
    exact mul_pos hmp (hc.trans_le hd1.1)
  have hdR : 0 ≤ cutMass ε R := by
    rw [cutMass_eq]
    exact mul_nonneg (Real.rpow_nonneg hR0.le _) (hc.le.trans hd1.1)
  choose u hu1 hu2 hu3 using hrow ε hε m hm1 [] (by simp)
  have hsm : √2 ^ s * m ^ (-s) * √2 ^ 2 ≤ 64 * R ^ (-s) := by
    have e1 : m ^ (-s) = √2 ^ s * R ^ (-s) := by
      rw [hRm, Real.mul_rpow h0.le hm0.le, ← mul_assoc, ← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero, one_mul]
    have e2 : √2 ^ s ≤ 4 := by
      calc √2 ^ s ≤ √2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hs1
        _ = √2 ^ 2 * √2 := by
          rw [← pow_succ]
          exact_mod_cast Real.rpow_natCast √2 3
        _ ≤ 4 := by rw [h2]; linarith
    have e3 : 0 ≤ √2 ^ s := Real.rpow_nonneg h0.le _
    have e4 : 0 ≤ R ^ (-s) := Real.rpow_nonneg hR0.le _
    rw [e1, h2]
    have e5 : √2 ^ s * √2 ^ s ≤ 4 * 4 := mul_le_mul e2 e2 e3 (by norm_num)
    calc _ = √2 ^ s * √2 ^ s * 2 * R ^ (-s) := by ring
      _ ≤ 64 * R ^ (-s) := mul_le_mul_of_nonneg_right (by linarith) e4
  refine ⟨alphaExp ε * cutMass ε R / (alphaExp ε * cutMass ε m) ^ 2, by positivity, ?_, fun w z => √2 ^ s * u w (√2 • z), fun w => ⟨contDiff_const.mul ((hu1 w).comp (contDiff_id.const_smul √2)), fun z => ?_⟩, fun y z => ?_⟩
  · have e1 : cutMass ε R ≤ R ^ (-alphaExp ε) * D := by
      rw [cutMass_eq]
      exact mul_le_mul_of_nonneg_left hd1.2 (Real.rpow_nonneg hR0.le _)
    have e2 : R ^ (-alphaExp ε) * c ≤ cutMass ε m := by
      rw [cutMass_eq]
      refine mul_le_mul ?_ hd1.1 hc.le hmp.le
      exact Real.rpow_le_rpow_of_nonpos hm0 hmR (by linarith)
    have e3 : 0 < R ^ (-alphaExp ε) := Real.rpow_pos_of_pos hR0 _
    have e4 : R ^ (-alphaExp ε) * R ^ alphaExp ε = 1 := by rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
    have hP : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR0 _
    have hα : 0 < alphaExp ε := by linarith
    have e5 : (alphaExp ε * cutMass ε R) / (alphaExp ε * cutMass ε m) ^ 2 ≤ D / c ^ 2 * R ^ alphaExp ε := by
      rw [div_le_iff₀ (by positivity)]
      calc alphaExp ε * cutMass ε R ≤ alphaExp ε * (R ^ (-alphaExp ε) * D) := mul_le_mul_of_nonneg_left e1 hα.le
        _ ≤ alphaExp ε ^ 2 * (R ^ (-alphaExp ε) * D) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = D / c ^ 2 * R ^ alphaExp ε * (alphaExp ε * (R ^ (-alphaExp ε) * c)) ^ 2 := by
          calc _ = alphaExp ε ^ 2 * (R ^ (-alphaExp ε) * D) * (R ^ (-alphaExp ε) * R ^ alphaExp ε) := by rw [e4, mul_one]
            _ = _ := by field_simp
        _ ≤ _ := by gcongr
    refine e5.trans (mul_le_mul_of_nonneg_right ?_ hP.le)
    linarith
  · have h5 := hasJet_dilate (hu1 w) h1 (Real.rpow_nonneg h0.le s) (hu3 w (√2 • z))
    refine h5.mono ?_
    rw [List.length_nil, pow_zero, mul_one, ← hs]
    have h6 : ‖scaledSite R w - z‖ ≤ ‖scaledSite m w - √2 • z‖ := by
      have e : scaledSite m w - √2 • z = √2 • (scaledSite R w - z) := by
        rw [smul_sub, scaledSite, scaledSite, smul_smul, hRm, mul_inv, mul_inv_cancel_left₀ h0.ne']
      rw [e, norm_smul, Real.norm_of_nonneg h0.le]
      exact le_mul_of_one_le_left (norm_nonneg _) h1
    have h7 : Real.exp (-‖scaledSite m w - √2 • z‖) ≤ Real.exp (-‖scaledSite R w - z‖) := Real.exp_le_exp.2 (neg_le_neg h6)
    have e4 : 0 ≤ R ^ (-s) := Real.rpow_nonneg hR0.le _
    have e6 : 0 ≤ D / c ^ 2 := by positivity
    calc _ = C * (√2 ^ s * m ^ (-s) * √2 ^ 2) * Real.exp (-‖scaledSite m w - √2 • z‖) := by ring
      _ ≤ C * (64 * R ^ (-s)) * Real.exp (-‖scaledSite R w - z‖) := by gcongr
      _ = 64 * C * R ^ (-s) * Real.exp (-‖scaledSite R w - z‖) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ e4) (Real.exp_pos _).le
        linarith
  · have e1 (w y : Site) : unitSource ε R (fun z => √2 ^ s * u w (√2 • z)) y = alphaExp ε * cutMass ε m * smoothingKernel m (y - w) := by
      have e2 := congrFun (hu2 w) y
      change unitSource ε m (u w) y = flowKernel ε m (w - y) at e2
      rw [unitSource, ← hs] at e2 ⊢
      have e3 : √2 • scaledSite R y = scaledSite m y := by rw [scaledSite, scaledSite, smul_smul, hRm, mul_inv, mul_inv_cancel_left₀ h0.ne']
      have e4 : R ^ (-s) * √2 ^ s = m ^ (-s) := by
        rw [hRm, Real.mul_rpow h0.le hm0.le, mul_right_comm, ← Real.rpow_add h0, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [e3, ← mul_assoc, e4, e2, flowKernel, ← FlowRunning.smoothingKernel_neg m (y - w), neg_sub]
    have hα : 0 < alphaExp ε := by linarith
    refine ((semigroup hm2 y z).mul_left (alphaExp ε * cutMass ε R)).congr_fun fun w => ?_
    rw [e1, e1]
    field_simp

end Phi44Eps.Proofs.SourceFlow
