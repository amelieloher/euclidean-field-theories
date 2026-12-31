module

public import Phi44Eps.Statements.S1314.GrowthRate
public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1314.GrowthRate.Scalar
import Phi44Eps.Proofs.S1314.GrowthRate.Setting
import Phi44Eps.Proofs.S1314.GrowthRate.Slope
import Phi44Eps.Proofs.S1314.GrowthRate.Window

/-!
# Proposition 14.4, The growth rate

Paper `paper/phi44eps.tex`, lines 5259–5312. The number `1/ν` is the slope of `log θ_*` (`exists_rate`), its first two terms are those of `exists_first_order`, and the bounds e.therm.growth are the exponentials of
those of `growth_bound`, with a ratio `ℓ = eⁿ` so large that `C/log ℓ ≤ η`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open Phi44Eps.Proofs.GrowthRate

/-- The bounds of the logarithm as bounds by powers. -/
private theorem power_bounds {x θ L q η E : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ) (hq : q ≤ η) (h : |Real.log θ - L * Real.log x| ≤ q * Real.log x + E) :
    (Real.exp E)⁻¹ * x ^ (L - η) ≤ θ ∧ θ ≤ Real.exp E * x ^ (L + η) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have h1 : q * Real.log x ≤ η * Real.log x := mul_le_mul_of_nonneg_right hq (Real.log_nonneg hx)
  obtain ⟨h2, h3⟩ := abs_le.1 h
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  exact ⟨(Real.le_log_iff_exp_le hθ).1 (by linarith), (Real.log_le_iff_le_exp hθ).1 (by linarith)⟩

/-- **Proposition 14.4, The growth rate** (`p.therm.nu`, line 5259). -/
theorem growthRate_of (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.ResponseAtSources.Stmt)
    (h4 : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) (h5 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) : Phi44Eps.GrowthRate.Stmt := by
  filter_upwards [exists_isGrowth h1 h2 h3 h4 h5, exists_first_order] with Cw hg hf
  obtain ⟨D, hg⟩ := hg
  obtain ⟨A, hf⟩ := hf
  refine (hg.and hf).mono ?_
  rintro K - ⟨⟨e₁, he₁, hg⟩, e₂, he₂, hf⟩
  refine ⟨A, min e₁ e₂, lt_min he₁ he₂, fun ε h0 hε => ?_⟩
  have H := hg ε h0 (hε.trans_le (min_le_left _ _))
  obtain ⟨B, hB⟩ := hf ε h0 (hε.trans_le (min_le_right _ _)) D H
  obtain ⟨L, hL, hθ⟩ := exists_rate H
  refine ⟨L⁻¹, inv_pos.2 (one_pos.trans_le hL), ?_, fun g₀ hg₀ η hη => ?_⟩
  · rw [one_div, inv_inv]
    exact slope_close hθ hB
  rw [one_div, inv_inv]
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 ((2 * D + 1) / η))
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hq : (2 * D + 1) / n ≤ η := (div_le_comm₀ hη (one_pos.trans_le hn1)).1 ((le_max_right _ _).trans hn)
  obtain ⟨N, hN, hwin⟩ := exists_window H hg₀ (Real.one_le_exp (Nat.cast_nonneg n))
  refine ⟨Real.exp (2 * ((2 + L) * Real.log N + D) + (2 + L) * n + 3 * D), Real.exp_pos _, fun g lam hg hgb r R hr hrR hw => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le (H.one_le.trans hr)
  exact power_bounds ((one_le_div hr0).2 hrR) (H.size g lam hgb r R hr hrR hw).1 hq
    (growth_bound H hgb hL (by exact_mod_cast hn1) (hθ n) hw hN (fun S hS hSR => hwin g lam hg hgb S R hw hS hSR) hr hrR)

end Phi44Eps.Proofs
