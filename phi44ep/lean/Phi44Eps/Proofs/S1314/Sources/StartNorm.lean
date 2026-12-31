module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.Sources.Slots
import Phi44Eps.Proofs.S1314.Sources.Laws
import Phi44Eps.Proofs.S1314.Sources.Norms
import Phi44Eps.Proofs.S1314.Sources.StartValue
import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.Derivatives.Small
import Phi44Eps.Proofs.S9.Derivatives.Source
import Phi44Eps.Proofs.S9.Derivatives.Norms
import Phi44Eps.Proofs.S9.LinearLoss.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The norms of the insertion at the first length

Paper `paper/phi44eps.tex`, lines 5180–5190: `[F_{r,r}]_{j,r} ≤ C` for `j ≤ 4`, and `[F_{r,r}]_{3,r} + [F_{r,r}]_{4,r} ≤ C g_r`. `exists_start_norm` is this bound for `E_{r,h}[𝓑_r]`, before the division by `θ_{r,r}`.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer

/-- Propositions 9.3 and 9.4 in the form `UnitBounds`, for all weak laws. -/
theorem exists_unitBounds : ∀ᶠ Cw : ℝ in atTop, ∃ B : ℝ, 0 ≤ B ∧ ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) → runningCoupling ε g lam R ≤ 1 ∧ ∀ h, IsSource h → UnitBounds B (runningCoupling ε g lam R) (logZJet ε g lam R) ε R h := by
  filter_upwards [derivativesAtSource, higherDerivativesSmall, Derivatives.exists_weakData] with Cw ⟨C, Cl, cl, hcl, k1⟩ ⟨CN, k2⟩ ⟨cW, hcW, CW', Cnk, k3⟩
  obtain ⟨P, hP, hexp⟩ := Derivatives.exists_pow_mul_exp_le (hcl 2) 8000
  let B : ℝ := |27 * CW' * (2 + cW⁻¹)| + |Cl 2| * P + |CN 8000|
  have hB1 : 27 * CW' * (2 + cW⁻¹) ≤ B := (le_abs_self _).trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hB2 : |Cl 2| * P ≤ B := (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hB3 : CN 8000 ≤ B := (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B, hB0, ((k1.and k2).and k3).mono ?_⟩
  rintro K - ⟨⟨⟨ε₁, hε₁, k1⟩, ε₂, hε₂, k2⟩, ε₃, hε₃, k3⟩
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ε h0 hε g lam hgb R hR hw => ?_⟩
  have e1 : ε < ε₁ := hε.trans_le (min_le_left _ _)
  have e2 : ε < ε₂ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε < ε₃ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have D := k3 ε h0 e3 g lam hgb R hR hw
  have hR0 := D.pos
  have hg0 := D.coupling_pos
  have hd {m : ℕ} (a : Fin m → Space) : configDiam (fun i => R • a i) / R = configDiam a := by
    rw [LinearLoss.configDiam_smul hR0, mul_div_cancel_left₀ _ hR0.ne']
  refine ⟨D.coupling_le, fun h hh => ⟨hB0, hg0.le, fun a u hu q hq => ?_, fun a q hq => ?_, fun k hk hk5 a q hq => ?_⟩⟩
  · have hA : 0 ≤ sourceAmplitude ε R (R • a) h := amplitudeFrom_nonneg hR0 fun _ => norm_nonneg _
    have h2 : logZJet ε g lam R 1 h q = ∫ φ, fieldPairing (q 0) φ ∂cutLaw ε g lam R h := jointCumulant_fin_one _ _
    rw [h2, hq]
    exact (D.toDecaying.mean_bound hcW hh hu).trans (mul_le_mul hB1 (le_add_of_nonneg_left zero_le_one) hA hB0)
  · have h1 := (k1 ε h0 e1 g lam hgb R hR hw h hh).2.2 2 le_rfl _ _ hq
    rw [mul_div_assoc, hd] at h1
    have h3 := Derivatives.configDiam_nonneg a
    have h4 := hexp (configDiam a) h3
    refine h1.trans ?_
    have h5 : Real.exp (-(cl 2 * configDiam a)) ≤ P * ((1 + configDiam a) ^ 8000)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h4
    calc _ ≤ |Cl 2| * (P * ((1 + configDiam a) ^ 8000)⁻¹) := mul_le_mul (le_abs_self _) h5 (Real.exp_pos _).le (abs_nonneg _)
      _ = |Cl 2| * P * ((1 + configDiam a) ^ 8000)⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hB2 (by positivity)
  · have h1 := (k2 ε h0 e2 g lam hgb R hR hw h hh).2 k 8000 (by omega) (by omega) _ _ hq
    rw [hd, div_eq_mul_inv] at h1
    refine h1.trans ?_
    have hA : 0 ≤ sourceAmplitude ε R (R • a 0) h := amplitudeFrom_nonneg hR0 fun _ => norm_nonneg _
    have h3 := Derivatives.configDiam_nonneg a
    have h4 : runningCoupling ε g lam R ^ ((k + 1 + 1) / 2 - 1) ≤ runningCoupling ε g lam R := pow_le_of_le_one hg0.le D.coupling_le (by omega)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hB3 h4 (by positivity) hB0) (by positivity)) (by positivity)

/-- **The norms of `E_{r,h}[𝓑_r]` at the length `r`** (lines 5180–5190). -/
theorem exists_start_norm : ∀ᶠ Cw : ℝ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    ∀ r : ℝ, K.Rstar ≤ r → WeakOn K ε g lam (Set.Icc K.Rstar r) → ∀ k ≤ 3, jetNorm ε r (insertionJet ε g lam r r) (k + 1) ≤ ENNReal.ofReal (C * slotCoupling (runningCoupling ε g lam r) k) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_start_value
  choose I hI h2 using exists_normConst
  filter_upwards [exists_unitBounds, exists_lawBounds] with Cw ⟨B, hB, k1⟩ ⟨C, Cl, cl, k2⟩
  have hS (k : ℕ) (hk : k ≤ 3) : I k ≤ ∑ t ∈ range 4, I t := single_le_sum (f := I) (fun _ _ => hI _) (mem_range.2 (by omega))
  have hS0 : 0 ≤ ∑ t ∈ range 4, I t := sum_nonneg fun _ _ => hI _
  refine ⟨C₁ * (B + B ^ 2) * ∑ t ∈ range 4, I t, by positivity, (k1.and k2).mono ?_⟩
  rintro K - ⟨⟨ε₁, hε₁, k1⟩, hR1, ε₂, hε₂, k2⟩
  refine ⟨min ε₁ ε₂, by positivity, fun ε h0 hε g lam hgb r hr hw k hk => ?_⟩
  obtain ⟨hg1, H⟩ := k1 ε h0 (hε.trans_le (min_le_left _ _)) g lam hgb r hr hw
  obtain ⟨hε5, k2⟩ := k2 ε h0 (hε.trans_le (min_le_right _ _))
  have hr1 := hR1.trans hr
  have L := (k2 g lam hgb _ hw (fun u hu => Set.Icc_subset_Icc_right hu.2) fun u hu => hu.1).subset (Set.singleton_subset_iff.2 (⟨hr, le_rfl⟩ : r ∈ Set.Icc K.Rstar r))
  have hμ : LawFam {r} (cutLaw ε g lam) := lawFam_length hε5 L (Set.singleton_subset_iff.2 (⟨hr1, le_rfl⟩ : r ∈ Set.Icc 1 r))
  have hP : FastFam {r} (flowKernel ε) := (fastFam_flowKernel ε one_pos hr1).comp id fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact ⟨hr1, le_rfl⟩
  have hrr : r ∈ ({r} : Set ℝ) := rfl
  have hsc := slotCoupling_nonneg (H 0 ⟨0, fun y => by simp⟩).coupling k
  refine (h2 k ε r hr1 _ (C₁ * (B + B ^ 2) * slotCoupling (runningCoupling ε g lam r) k) (by positivity) fun h hh x q hq => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hr0 := one_pos.trans_le hr1
    have hx (i : Fin (k + 1)) : x i = r • (r⁻¹ • x i) := by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hqf (i : Fin (k + 1)) := Derivatives.probe_finite (hq i)
    have hW (m : ℕ) : IsLinearAt (logJet (cutLaw ε g lam r)) (m + 1) h := (hμ.jet r hrr).linear (m + 1) (Nat.le_add_left 1 m) h hh
    rw [insertionJet_eq, pairJet_eq hμ hP hrr (by omega) hh hqf]
    refine (h1 hk hε5 (H h hh) hg1 (hμ.jet r hrr) hr1 hh (a := fun i => r⁻¹ • x i) (fun i => hx i ▸ hq i) (summable_traceTerm hP hμ.rapid (hW _) hrr (by omega) hh hqf) fun J => summable_driftTerm' hP hμ.rapid hμ.rapid hW hW hrr (by omega) hh J hqf).trans_eq ?_
    rw [← hx, LinearLoss.configDiam_smul (inv_pos.2 hr0), inv_mul_eq_div, mul_div_assoc]
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS k hk) (by positivity)) hsc

end Phi44Eps.Proofs.SourceFlow
