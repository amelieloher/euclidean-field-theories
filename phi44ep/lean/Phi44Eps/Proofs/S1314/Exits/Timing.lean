module

public import Phi44Eps.Defs.S1314.MeanField
public import Phi44Eps.Statements.S8.Insertion
public import Phi44Eps.Statements.S7.FlowStatements
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.S1314.Exits.Measurable
import Phi44Eps.Proofs.S1314.Exits.Start
import Phi44Eps.Proofs.S8.Response.Law
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of the derivative in the mass

Paper `paper/phi44eps.tex`, lines 4965–4971. On an interval `[a,b]` of masses `λ_s` the inequalities of Lemma 13.4 and `c R/r ≤ θ_{r,R} ≤ C (R/r)^{7/4}` are integrated over `s`. The functions of `s` are bounded, and measurable by
`Measurable.lean`, so all integrals converge.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.NearCriticalExit

variable {ε : ℝ} {g : ℝ≥0∞} {lam R R₀ : ℝ}

/-- Two values of `y_R` whose quotient is between `1 + δ/2` and `2` have logarithms with a difference between `δ/2` and `1`. -/
theorem log_sub_bounds {p q δ : ℝ} (hq : 0 < q) (h1 : q ≤ (1 - δ / 2) * p) (hp : 0 < p) (h2 : p ≤ 2 * q) : δ / 2 ≤ Real.log p - Real.log q ∧ Real.log p - Real.log q ≤ 1 := by
  constructor
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h3
    have h4 : q / p ≤ 1 - δ / 2 := (div_le_iff₀ hp).2 h1
    linarith
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h3
    have h4 : p / q ≤ 2 := (div_le_iff₀ hq).2 h2
    linarith

/-- `∫_{R₀}^R θ_{r,R} dr/r ≤ C R²` if `θ_{r,R} ≤ C (R/r)^{7/4}`. -/
private theorem average_le {C : ℝ} (hC : 0 ≤ C) (h0 : 1 ≤ R₀) (hR : R₀ ≤ R) (hi : IntervalIntegrable (fun r => response ε g lam R r / r) volume R₀ R)
    (h : ∀ r ∈ Icc R₀ R, response ε g lam R r ≤ C * (R / r) ^ (7 / 4 : ℝ)) : ∫ r in R₀..R, response ε g lam R r / r ≤ C * R ^ 2 := by
  have hR0 : 0 < R₀ := one_pos.trans_le h0
  have hR1 := hR0.trans_le hR
  have hn : (0 : ℝ) ∉ uIcc R₀ R := by
    rw [uIcc_of_le hR]
    exact fun hx => absurd hx.1 hR0.not_ge
  have h1 : IntervalIntegrable (fun r : ℝ => C * R ^ 2 * r ^ (-2 : ℤ)) volume R₀ R := (intervalIntegral.intervalIntegrable_zpow (.inr hn)).const_mul _
  calc ∫ r in R₀..R, response ε g lam R r / r ≤ ∫ r in R₀..R, C * R ^ 2 * r ^ (-2 : ℤ) := by
        refine intervalIntegral.integral_mono_on hR hi h1 fun r hr => ?_
        have hr1 := h0.trans hr.1
        have hr0 : 0 < r := one_pos.trans_le hr1
        have h2 : (R / r) ^ (7 / 4 : ℝ) ≤ (R / r) ^ 2 := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hr0).2 hr.2) (by norm_num)
        calc response ε g lam R r / r ≤ C * (R / r) ^ 2 / r := div_le_div_of_nonneg_right ((h r hr).trans (mul_le_mul_of_nonneg_left h2 hC)) hr0.le
          _ ≤ C * (R / r) ^ 2 := div_le_self (by positivity) hr1
          _ = _ := by rw [zpow_neg, zpow_ofNat, div_pow]; ring
    _ = C * R ^ 2 * (R₀⁻¹ - R⁻¹) := by
        rw [intervalIntegral.integral_const_mul, integral_zpow (.inr ⟨by norm_num, hn⟩), show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one, zpow_neg_one]
        push_cast
        ring
    _ ≤ C * R ^ 2 := by
        refine mul_le_of_le_one_right (by positivity) ?_
        have h3 : R₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h0
        have h4 : 0 < R⁻¹ := inv_pos.2 hR1
        linarith

/-- **The integrals over the masses** between `λ_a` and `λ_b` (lines 4965–4971). -/
theorem timing {a b c₁ C₁ c₂ C₂ : ℝ} (hab : a ≤ b) (h0 : 1 ≤ R₀) (hR : R₀ ≤ R) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc₂ : 0 < c₂)
    (hp : ∀ s ∈ Icc a b, IsFlowParam ε g (nearCriticalMass ε g s) ∧ cutSusceptibility ε g (nearCriticalMass ε g s) R < ⊤ ∧ 0 < cutChi ε g (nearCriticalMass ε g s) R)
    (hd : ∀ s ∈ Icc a b, IntervalIntegrable (fun r => response ε g (nearCriticalMass ε g s) R r / r) volume R₀ R ∧
      ∃ D : ℝ, HasDerivAt (fun s => Real.log (cutChi ε g (nearCriticalMass ε g s) R)) (-D) s ∧
        c₁ * response ε g (nearCriticalMass ε g s) R R₀ ≤ D ∧
        D ≤ C₁ * (response ε g (nearCriticalMass ε g s) R R₀ + ∫ r in R₀..R, response ε g (nearCriticalMass ε g s) R r / r))
    (hθ : ∀ s ∈ Icc a b, ∀ r ∈ Icc R₀ R, c₂ * (R / r) ≤ response ε g (nearCriticalMass ε g s) R r ∧ response ε g (nearCriticalMass ε g s) R r ≤ C₂ * (R / r) ^ (7 / 4 : ℝ)) :
    let θ : ℝ → ℝ := fun s => response ε g (nearCriticalMass ε g s) R R₀
    let I : ℝ → ℝ := fun s => ∫ r in R₀..R, response ε g (nearCriticalMass ε g s) R r / r
    let L : ℝ := Real.log (cutChi ε g (nearCriticalMass ε g a) R) - Real.log (cutChi ε g (nearCriticalMass ε g b) R)
    IntervalIntegrable θ volume a b ∧ IntervalIntegrable I volume a b ∧
      c₁ * ∫ s in a..b, θ s ≤ L ∧ L ≤ C₁ * ∫ s in a..b, (θ s + I s) ∧
      c₂ * (R / R₀) * (b - a) ≤ ∫ s in a..b, θ s ∧ ∫ s in a..b, (θ s + I s) ≤ 2 * C₂ * R ^ 2 * (b - a) := by
  intro θ I L
  have hR0 : 0 < R₀ := one_pos.trans_le h0
  have hR1 := hR0.trans_le hR
  have hmem : R₀ ∈ Icc R₀ R := ⟨le_rfl, hR⟩
  have hsub : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hθ0 (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ θ s := le_trans (by positivity) (hθ s hs R₀ hmem).1
  have hI0 (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ I s := intervalIntegral.integral_nonneg hR fun r hr =>
    have hr0 : 0 < r := hR0.trans_le hr.1
    div_nonneg (le_trans (by positivity) (hθ s hs r hr).1) hr0.le
  have hθ1 (s : ℝ) (hs : s ∈ Icc a b) : θ s ≤ C₂ * R ^ 2 := by
    refine (hθ s hs R₀ hmem).2.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    calc (R / R₀) ^ (7 / 4 : ℝ) ≤ (R / R₀) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ((one_le_div hR0).2 hR) (by norm_num)
      _ = (R / R₀) ^ 2 := Real.rpow_two _
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_self hR1.le h0) 2
  have hI1 (s : ℝ) (hs : s ∈ Icc a b) : I s ≤ C₂ * R ^ 2 := average_le hC₂ h0 hR (hd s hs).1 fun r hr => (hθ s hs r hr).2
  -- a bounded measurable function is integrable
  have hint {F : ℝ → ℝ} (hm : AEStronglyMeasurable F (volume.restrict (Icc a b))) (h1 : ∀ s ∈ Icc a b, 0 ≤ F s) {M : ℝ} (h2 : ∀ s ∈ Icc a b, F s ≤ M) :
      IntervalIntegrable F volume a b := by
    refine (intervalIntegrable_const (c := M)).mono_fun' (hm.mono_measure (Measure.restrict_mono hsub le_rfl)) ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs => ?_))
    change ‖F s‖ ≤ M
    rw [Real.norm_of_nonneg (h1 s (hsub hs))]
    exact h2 s (hsub hs)
  have hmono := (strictMono_mass ε g).monotone
  have iθ : IntervalIntegrable θ volume a b := by
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl
    · exact hint (aestronglyMeasurable_response measurableSet_Icc hmono hR1 (InsertionResponse.isInsertion_flowKernel (hp a ⟨le_rfl, hab⟩).1 hR0) fun s hs => ⟨(hp s hs).1, (hp s hs).2.1⟩)
        hθ0 hθ1
  have iI : IntervalIntegrable I volume a b := by
    have hp0 := (hp a ⟨le_rfl, hab⟩).1
    refine hint ((aestronglyMeasurable_response measurableSet_Icc hmono hR1 (isInsertion_averagedKernel ⟨hp0.1, hp0.2.1.trans (by norm_num)⟩ h0 hR) fun s hs =>
      ⟨(hp s hs).1, (hp s hs).2.1⟩).congr ?_) hI0 hI1
    exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun s hs => (averaged_eq (hp s hs).1 h0 hR (hp s hs).2.1 (hp s hs).2.2).symm)
  set f : ℝ → ℝ := fun s => Real.log (cutChi ε g (nearCriticalMass ε g s) R) with hf
  have hder (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt f (deriv f s) s ∧ c₁ * θ s ≤ -deriv f s ∧ -deriv f s ≤ C₁ * (θ s + I s) := by
    obtain ⟨-, D, h1, h2, h3⟩ := hd s hs
    rw [h1.deriv, neg_neg]
    exact ⟨h1, h2, h3⟩
  have iD : IntervalIntegrable (deriv f) volume a b := by
    refine ((iθ.const_mul |c₁|).add ((iθ.add iI).const_mul C₁)).mono_fun' (measurable_deriv f).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs => ?_))
    obtain ⟨-, h2, h3⟩ := hder s (hsub hs)
    have p1 := hθ0 s (hsub hs)
    have p2 := hI0 s (hsub hs)
    have p3 : 0 ≤ C₁ * (θ s + I s) := by positivity
    have p4 : -(|c₁| * θ s) ≤ c₁ * θ s := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le c₁) p1
    have p5 : 0 ≤ |c₁| * θ s := by positivity
    change ‖deriv f s‖ ≤ |c₁| * θ s + C₁ * (θ s + I s)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hL : ∫ s in a..b, -deriv f s = L := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => (hder s (by rwa [uIcc_of_le hab] at hs)).1) iD, neg_sub]
  refine ⟨iθ, iI, ?_, ?_, ?_, ?_⟩
  · rw [← hL, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (iθ.const_mul _) iD.neg fun s hs => (hder s hs).2.1
  · rw [← hL, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab iD.neg ((iθ.add iI).const_mul _) fun s hs => (hder s hs).2.2
  · have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const iθ fun s hs => (hθ s hs R₀ hmem).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  · have h1 := intervalIntegral.integral_mono_on hab (iθ.add iI) (intervalIntegrable_const (c := 2 * C₂ * R ^ 2)) fun s hs => by
      linarith [hθ1 s hs, hI1 s hs]
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at h1

end Phi44Eps.Proofs.NearCriticalExit
