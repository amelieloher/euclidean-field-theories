module

public import Phi44Eps.Proofs.S8.Profile.Flow
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Weak.Proof
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S8.Response.Main

/-!
# The critical field is in the range of the comparison

Paper `paper/phi44eps.tex`, line 2491. At `λ = λ_c` the law is weak on `[R_*,∞)` and `1 ≤ y_R ≤ 1 + C g_R` by Proposition 8.3(i). So Theorem 7.8(i) gives the moments and (e.crit.slow) the slow variation of `g_R`.
All constants are chosen before `δ`, `g_w`, `R_*`. The first consequence is (e.crit.test).
-/

public section

open Set Filter
open scoped Topology ENNReal

namespace Phi44Eps.Proofs

namespace Comparison

private theorem momentBounds_max {Ck : ℕ → ℝ} {Cnk : ℕ → ℕ → ℝ} {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hg : 0 ≤ runningCoupling ε g lam R) (h : MomentBounds Ck Cnk ε g lam R) :
    MomentBounds (fun k => max (Ck k) 0) (fun n k => max (Cnk n k) 0) ε g lam R :=
  ⟨fun k => (h.1 k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
    fun n k hn => (h.2 n k hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hg _)))⟩

/-- The critical field is in the range, with constants that depend on `C_w` only. -/
theorem eventually_range : ∀ᶠ Cw in atTop, ∃ (Ck : ℕ → ℝ) (Cnk : ℕ → ℕ → ℝ) (C₁ : ℝ), (∀ k, 0 ≤ Ck k) ∧ (∀ n k, 0 ≤ Cnk n k) ∧ 0 ≤ C₁ ∧
    ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
      CriticalObjectsWellDefined ε g ∧ CriticalRange Ck Cnk C₁ ε g (criticalMass ε g) K.Rstar := by
  filter_upwards [weakRegionTheorem, criticalMassFlowCritical, slowVariation] with Cw h1 h2 h3
  obtain ⟨r₁, Ck, Cnk, C, h1⟩ := h1.exists
  obtain ⟨C₁, h2⟩ := h2
  refine ⟨fun k => max (Ck k) 0, fun n k => max (Cnk n k) 0, max C₁ 0, fun k => le_max_right _ _, fun n k => le_max_right _ _, le_max_right _ _, ?_⟩
  have h4 : ForStaticConstants Cw fun K => (0 < K.δ ∧ K.δ ≤ 1 / 10) ∧ 2 ≤ K.Rstar ∧ ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
      ∀ R₁ : ℝ, K.Rstar ≤ R₁ → InStrip K.δ ε g lam (Icc K.Rstar R₁) → ∀ R ∈ Icc K.Rstar R₁, MomentBounds Ck Cnk ε g lam R := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with δ hδ
    filter_upwards [h1 δ hδ.1 hδ.2] with gw h5
    filter_upwards [h5, eventually_ge_atTop 2] with Rstar h6 h7
    obtain ⟨-, c, -, εstar, hε, h8⟩ := h6
    exact ⟨hδ, h7, εstar, hε, fun ε h0 h1 g lam hg R₁ hR hs => (h8 ε h0 h1 g lam hg R₁ hR hs).2.1⟩
  refine ((h2.and h3).and h4).mono fun K _ ⟨⟨h2, h3⟩, hδ, hT, h4⟩ => ?_
  obtain ⟨ε₂, hε₂, h2⟩ := h2
  obtain ⟨ε₃, hε₃, h3⟩ := h3
  obtain ⟨ε₄, hε₄, h4⟩ := h4
  refine ⟨min (min ε₂ ε₃) (min ε₄ (1 / 10)), lt_min (lt_min hε₂ hε₃) (lt_min hε₄ (by norm_num)), fun ε h0 hε g hg => ?_⟩
  obtain ⟨⟨e2, e3⟩, e4, e5⟩ := (lt_min_iff.1 hε).imp lt_min_iff.1 lt_min_iff.1
  obtain ⟨hw, hgb, hweak, hmass, -⟩ := h2 ε h0 e2 g hg
  obtain ⟨hs, hslow⟩ := h3 ε h0 e3 g _ hgb
  have hat (t : ℝ) (ht : K.Rstar ≤ t) := hs t ht (hweak t ht)
  refine ⟨hw, ⟨h0, e5.le, hgb⟩, by linarith, fun t ht => (hweak t ht).chi_lt_top, fun t ht => (hweak t ht).mass.trans hδ.2, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t R ht hR => ?_⟩
  · obtain ⟨h5, h6⟩ := hmass t ht
    rw [abs_of_nonneg (by linarith)]
    have h7 := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (hat t ht).2.1.le
    linarith
  · obtain ⟨-, -, -, -, -, h5⟩ := hat t ht
    have h6 := (runningEquations ε g _ t ⟨h0, e5.le, hgb⟩ (by linarith) (hweak t ht).chi_lt_top).2.1
    linarith
  · exact momentBounds_max (hat t ht).2.1.le (h4 ε h0 e4 g _ hgb t ht (hweak.mono Icc_subset_Ici_self).inStrip t ⟨ht, le_rfl⟩)
  · exact (hslow t R ht hR (hweak.mono fun s hs => ht.trans hs.1)).1

end Comparison

open Comparison

/-- **The comparison for functions on the lattice** (`Phi44Eps.ProfileComparison.partTest.Stmt`, e.crit.test, line 2554). -/
theorem profileComparisonTest : Phi44Eps.ProfileComparison.partTest.Stmt := by
  filter_upwards [eventually_range] with Cw h
  obtain ⟨Ck, Cnk, C₁, h1, h2, h3, h⟩ := h
  choose C hC hbound using fun k => exists_test_bound h1 h2 h3 k
  refine ⟨C, h.mono fun K _ ⟨εstar, hε, h⟩ => ⟨εstar, hε, fun ε h0 h1 g hg => ⟨(h ε h0 h1 g hg).1, fun R hR k ψ hψ => ?_⟩⟩⟩
  exact hbound k (h ε h0 h1 g hg).2 R hR ψ fun x z => by rw [one_mul]; exact hψ x z

end Phi44Eps.Proofs
