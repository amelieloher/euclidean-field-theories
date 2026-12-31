module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44.Proofs.S8b.Zstep.IntegralJets
import Phi44.Proofs.S8b.Zstep.JetAlgebra

/-! The integration of the covariance derivatives in paper lines 2539 and 2668. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ContDiff Interval

/-- A common jet envelope integrates over the unit interpolation interval
without a loss in its coefficient. -/
public theorem exports_interpolation_jet {N : ℕ} [NeZero N] {k : ℕ} {r : ℝ}
    {F : ℝ → TorusField N → ℝ} {G : TorusField N → ℝ} (C : ℕ → ℝ)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ k (F u))
    (hG : ContDiff ℝ k G)
    (hInt : ∀ φ, IntervalIntegrable (fun u => F u φ) volume 0 1)
    (hEq : ∀ φ, G φ = ∫ u in (0 : ℝ)..1, F u φ)
    (hC : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ C j)
    (hB : ∀ j, 1 ≤ j → j ≤ k → ∀ u ∈ Set.Icc (0 : ℝ) 1, DerivBound r j (F u) (C j))
    (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ k) :
    DerivBound r j G (C j) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let W (u : ℝ) (φ : TorusField N) := if u ∈ Set.Ioc (0 : ℝ) 1 then F u φ else 0
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hm : μ.real Set.univ = 1 := by simp [μ, Measure.real, Real.volume_Ioc]
  have hae (φ : TorusField N) : (fun u => W u φ) =ᵐ[μ] fun u => F u φ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    exact ite_eq_left hu
  have hi (φ : TorusField N) : Integrable (fun u => W u φ) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hInt φ)).congr (hae φ).symm
  have he (φ : TorusField N) : G φ = ∫ u, W u φ ∂μ := by
    rw [hEq, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (hae φ).symm
  have hw (u : ℝ) : ContDiff ℝ k (W u) := by
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · simpa only [W, ite_eq_left hu] using hF u (Set.Ioc_subset_Icc_self hu)
    · simpa only [W, ite_eq_right hu] using (contDiff_const (c := (0 : ℝ)))
  have hb (l : ℕ) (hl₀ : 1 ≤ l) (hl : l ≤ k) (u : ℝ) :
      DerivBound r l (W u) (C l) := by
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · simpa only [W, ite_eq_left hu] using hB l hl₀ hl u (Set.Ioc_subset_Icc_self hu)
    · intro φ xs
      have hw₀ : W u = fun _ => 0 := by funext φ; exact ite_eq_right hu
      rw [hw₀, derivEntry, iteratedFDeriv_const_of_ne (by omega : l ≠ 0), Pi.zero_apply, zero_apply, abs_zero]
      exact mul_nonneg (hC l hl₀ hl) (zstep_envGrowth_nonneg xs φ)
  simpa only [hm, one_mul] using zstep_integral_jetBound C hw hG hi he hb j hj₀ hj

/-- In the interpolation identity for a linearly observed wave, the
Gaussian mean has no third jet. Only the integrated covariance contributes. -/
public theorem exports_interpolated_linear_mean_bound {N : ℕ} [NeZero N] {r K : ℝ}
    {E₀ E₁ : TorusField N → ℝ} {Cov : ℝ → TorusField N → ℝ}
    (hK : 0 ≤ K) (h₀ : ContDiff ℝ 3 E₀) (h₁ : ContDiff ℝ 3 E₁)
    (hlinear : ∀ φ xs, derivEntry 3 E₀ φ xs = 0)
    (hCov : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 3 (Cov u))
    (hInt : ∀ φ, IntervalIntegrable (fun u => Cov u φ) volume 0 1)
    (hEq : ∀ φ, E₁ φ = E₀ φ - ∫ u in (0 : ℝ)..1, Cov u φ)
    (hBound : ∀ j, 1 ≤ j → j ≤ 3 → ∀ u ∈ Set.Icc (0 : ℝ) 1, DerivBound r j (Cov u) K) :
    DerivBound r 3 E₁ K := by
  let G := fun φ => E₀ φ - E₁ φ
  have hG : ContDiff ℝ 3 G := h₀.sub h₁
  have hg (φ : TorusField N) : G φ = ∫ u in (0 : ℝ)..1, Cov u φ := by
    dsimp only [G]
    rw [hEq φ, sub_sub_cancel]
  have h := exports_interpolation_jet (fun _ => K) hCov hG hInt hg (fun _ _ _ => hK)
    hBound 3 (by decide) le_rfl
  intro φ xs
  have hj := h φ xs
  change |derivEntry 3 (fun φ => E₀ φ - E₁ φ) φ xs| ≤ _ at hj
  unfold derivEntry at hj
  rw [fun_iteratedFDeriv_sub_apply h₀.contDiffAt h₁.contDiffAt, sub_apply] at hj
  change |derivEntry 3 E₀ φ xs - derivEntry 3 E₁ φ xs| ≤ _ at hj
  simpa only [hlinear, zero_sub, abs_neg] using hj

end Phi44.Proofs
