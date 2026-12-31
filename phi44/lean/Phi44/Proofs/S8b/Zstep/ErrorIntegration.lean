module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S8b.Zstep.IntegralJets
import Phi44.Proofs.S8b.Zstep.JetAlgebra

/-! # The common field envelope for the integral in (2155) -/

open MeasureTheory
open scoped ContDiff Interval

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Integrating the three-factor cumulant against the Taylor weight preserves
a uniform field-derivative envelope. The whole integral is already smooth
from the exact interpolation identity when it is used at line 2227. -/
public theorem zstep_taylor_jet {k : ℕ} {r : ℝ} {F : ℝ → TorusField N → ℝ}
    {G : TorusField N → ℝ} (C : ℕ → ℝ)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ k (F u))
    (hG : ContDiff ℝ k G)
    (hInt : ∀ φ, IntervalIntegrable (fun u => (1 - u) * F u φ) volume 0 1)
    (hEq : ∀ φ, G φ = ∫ u in (0 : ℝ)..1, (1 - u) * F u φ)
    (hC : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ C j)
    (hB : ∀ j, 1 ≤ j → j ≤ k → ∀ u ∈ Set.Icc (0 : ℝ) 1, DerivBound r j (F u) (C j))
    (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ k) :
    DerivBound r j G (C j) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let W (u : ℝ) (φ : TorusField N) := if u ∈ Set.Ioc (0 : ℝ) 1 then (1 - u) * F u φ else 0
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hm : μ.real Set.univ = 1 := by simp [μ, Measure.real, Real.volume_Ioc]
  have hae : ∀ φ, (fun u => W u φ) =ᵐ[μ] fun u => (1 - u) * F u φ := by
    intro φ
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    exact ite_eq_left hu
  have hi (φ : TorusField N) : Integrable (fun u => W u φ) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hInt φ)).congr (hae φ).symm
  have he (φ : TorusField N) : G φ = ∫ u, W u φ ∂μ := by
    rw [hEq, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (hae φ).symm
  have hw (u : ℝ) : ContDiff ℝ k (W u) := by
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · simpa only [W, ite_eq_left hu] using contDiff_const.mul (hF u (Set.Ioc_subset_Icc_self hu))
    · simpa only [W, ite_eq_right hu] using (contDiff_const (c := (0 : ℝ)))
  have hb (l : ℕ) (hl₀ : 1 ≤ l) (hl : l ≤ k) (u : ℝ) :
      DerivBound r l (W u) (C l) := by
    intro φ xs
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · have hJ := hF u (Set.Ioc_subset_Icc_self hu)
      have hwl : (l : WithTop ℕ∞) ≤ k := by exact_mod_cast hl
      have hS : |1 - u| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
      have hE : 0 ≤ envGrowth r 1 xs φ := zstep_envGrowth_nonneg xs φ
      have hwEq : W u = (1 - u) • F u := by funext φ; exact ite_eq_left hu
      unfold derivEntry
      rw [hwEq, iteratedFDeriv_const_smul_apply (hJ.of_le hwl).contDiffAt, smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB l hl₀ hl u (Set.Ioc_subset_Icc_self hu) φ xs)
        (abs_nonneg _)).trans (mul_le_of_le_one_left (mul_nonneg (hC l hl₀ hl) hE) hS)
    · have hwEq : W u = fun _ => 0 := by funext φ; exact ite_eq_right hu
      rw [hwEq, derivEntry, iteratedFDeriv_const_of_ne (by omega : l ≠ 0), Pi.zero_apply, zero_apply, abs_zero]
      exact mul_nonneg (hC l hl₀ hl) (zstep_envGrowth_nonneg xs φ)
  have h := zstep_integral_jetBound C hw hG hi he hb j hj₀ hj
  simpa only [hm, one_mul] using h

end Phi44.Proofs
