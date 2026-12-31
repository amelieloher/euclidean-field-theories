module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S8a.StepA.IntegrateJets
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# The derivative bound for the integrated interpolation error

Uniform derivative estimates on the interpolation slices transfer to
their integral over the unit interval (paper lines 2031–2039).
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Passing the derivative estimate under the unit-interval integral
preserves the envelope and the bound on its coefficient. -/
public theorem stepA_intervalDerivBound {n : ℕ} {r A : ℝ} (hA : 0 ≤ A)
    (F : ℝ → TorusField N → ℝ) (G : TorusField N → ℝ)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ n (F u))
    (hG : ContDiff ℝ n G)
    (hI : ∀ φ, IntervalIntegrable (fun u => F u φ) volume 0 1)
    (hGval : ∀ φ, G φ = ∫ u in (0 : ℝ)..1, F u φ)
    (hbound : ∀ k, 1 ≤ k → k ≤ n → ∀ u ∈ Set.Icc (0 : ℝ) 1, DerivBound r k (F u) A) :
    ∀ k, 1 ≤ k → k ≤ n → DerivBound r k G A := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let f (u : ℝ) : TorusField N → ℝ := if u ∈ Set.Icc (0 : ℝ) 1 then F u else fun _ => 0
  have hmem : ∀ᵐ u ∂μ, u ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono Set.Ioc_subset_Icc_self
  have hs (u : ℝ) : ContDiff ℝ n (f u) := by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · simpa only [f, ite_eq_left hu] using hF u hu
    · simp only [f, ite_eq_right hu, contDiff_const]
  have hae (φ : TorusField N) : (fun u => f u φ) =ᵐ[μ] (fun u => F u φ) :=
    hmem.mono fun u hu => by simp only [f, ite_eq_left hu]
  have he (φ : TorusField N) : G φ = ∫ u, f u φ ∂μ := by
    rw [integral_congr_ae (hae φ)]
    simpa only [intervalIntegral.integral_of_le zero_le_one, μ] using hGval φ
  have hi (φ : TorusField N) : Integrable (fun u => f u φ) μ :=
    ((hI φ).1).congr (hae φ).symm
  have hd (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (u : ℝ) : DerivBound r k (f u) A := by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · simpa only [f, ite_eq_left hu] using hbound k hk hn u hu
    · intro φ xs
      have hf0 : f u = fun _ => 0 := by simp only [f, ite_eq_right hu]
      rw [hf0, derivEntry, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply,
        zero_apply, abs_zero]
      exact mul_nonneg hA (Finset.sum_nonneg fun _ _ => by
        simp only [Pi.one_apply, one_mul]
        positivity)
  have hloc : ∀ k, 1 ≤ k → k ≤ n → ∀ φ (y : TorusSite N) (xs : Fin k → TorusSite N),
      ∃ B : ℝ, ∀ u (s : ℝ), |s| < 1 → |derivEntry k (f u) (φ + s • Pi.single y 1) xs| ≤ B := by
    intro k hk hn φ y xs
    let B (s : ℝ) := A * envGrowth r 1 xs (φ + s • Pi.single y 1)
    have hB : Continuous B := by
      unfold B envGrowth
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hnonempty : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn hnonempty hB.continuousOn
    exact ⟨B s₀, fun u s h => (hd k hk hn u _ _).trans (hs₀ (Set.Ioo_subset_Icc_self (abs_lt.mp h)))⟩
  intro k hk hn φ xs
  obtain ⟨hInt, heq⟩ := stepA_integral_derivEntry μ f G hs hG hi he hloc k hn φ xs
  rw [heq]
  calc
    _ ≤ ∫ u, |derivEntry k (f u) φ xs| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, A * envGrowth r 1 xs φ ∂μ :=
      integral_mono hInt.abs (integrable_const _) fun u => hd k hk hn u φ xs
    _ = _ := by simp [μ]

end Phi44.Proofs
