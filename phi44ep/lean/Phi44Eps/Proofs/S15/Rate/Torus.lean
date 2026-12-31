module

public import Phi44Eps.Statements.S15.ResponseStatements
import Phi44Eps.Proofs.S15.Rate.Quotient
import Phi44Eps.Proofs.S15.Spectrum.Critical
import Phi44Eps.Proofs.S15.Spectrum.Torus

/-!
# Dependence on the rate on a torus

Paper `paper/phi44eps.tex`, `l.vol.rate` (line 5894), lines 5901 and 5922. The target is `responseRateDependenceTorus`. By e.vol.quadratic the number `Γ_κ[v]` is `∫ u/(u+κ) σ_v(du)`, and `L(κ)^α = Γ_κ[v₀]`. For the zero wave `∫ u σ(du) = 1`,
which gives `L(κ')^{-α} - L(κ)^{-α} ≥ κ' - κ` (`torus_gap`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs

namespace RateDependence

variable {n : ℕ} [NeZero n] {ε lam : ℝ} {g : ℝ≥0∞}

/-- The spectral measure on a torus, without a dynamics. -/
private theorem exists_torusMeasure (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (lam : ℝ) (v : TorusField n) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ (Set.Iio 0) = 0 ∧ Integrable (fun u : ℝ => u) σ ∧ ∫ u, u ∂σ = ∑ x, v x ^ 2 ∧
      ∀ κ : ℝ, 0 < κ → torusSpinResponse ε g lam n κ v = ∫ u, u / (u + κ) ∂σ := by
  obtain ⟨Ω, mΩ, P, W, φ, hP, h⟩ : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n),
      IsProbabilityMeasure P ∧ IsTorusDynamics ε g lam n W φ P := SpectrumKernel.exists_torusDynamics hε hg hg' lam ⟨n, NeZero.pos n⟩
  obtain ⟨σ, hσ, -, h1⟩ := SpectrumKernel.exists_torusSpectrum hε hg hg' h v
  exact ⟨σ, hσ.finite, hσ.nonneg, hσ.first_moment.1, hσ.first_moment.2.2.trans (tsum_fintype _), fun κ hκ => (h1 κ hκ).symm.trans (hσ.quadratic κ hκ)⟩

theorem alphaExp_pos (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) : 0 < alphaExp ε := by
  have := hε.1
  unfold alphaExp
  positivity

theorem torusSpinResponse_nonneg (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (lam : ℝ) (v : TorusField n) {κ : ℝ} (hκ : 0 < κ) : 0 ≤ torusSpinResponse ε g lam n κ v := by
  obtain ⟨σ, _, h0, -, -, h⟩ := exists_torusMeasure hε hg hg' lam v
  rw [h κ hκ]
  exact quotient_nonneg h0 hκ

/-- The zero wave has norm one. -/
private theorem sum_sq_zeroWave : ∑ x, zeroWave n x ^ 2 = 1 := by
  have hn : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have := NeZero.pos n
    positivity
  have h1 (x : TorusSite n) : zeroWave n x ^ 2 = ((n : ℝ) ^ 3)⁻¹ := by
    rw [zeroWave, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg_one]
    norm_num
  have hc : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 3 := by
    simp only [TorusSite, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hc, mul_inv_cancel₀ hn.ne']

/-- `L(κ')^{-α} - L(κ)^{-α} ≥ κ' - κ` on a torus (paper, line 5924), without quotients. -/
theorem torus_gap (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (lam : ℝ) {κ κ' : ℝ} (hκ : 0 < κ) (h : κ ≤ κ') :
    torusSpinResponse ε g lam n κ' (zeroWave n) * (1 + (κ' - κ) * torusSpinResponse ε g lam n κ (zeroWave n)) ≤ torusSpinResponse ε g lam n κ (zeroWave n) := by
  obtain ⟨σ, _, h0, h1, h2, h3⟩ := exists_torusMeasure hε hg hg' lam (zeroWave n)
  rw [h3 κ hκ, h3 κ' (hκ.trans_le h)]
  exact quotient_gap h0 h1 (h2.trans sum_sq_zeroWave) hκ h

end RateDependence

open RateDependence

/-- **Lemma 15.10, Dependence on the rate**, on a torus (`Phi44Eps.ResponseRateDependence.partTorus.Stmt`; paper, `l.vol.rate`, line 5899). -/
theorem responseRateDependenceTorus : Phi44Eps.ResponseRateDependence.partTorus.Stmt := by
  intro ε hε g hg hg' lam n _ L
  have hα := alphaExp_pos hε
  have hanti (v : TorusField n) : AntitoneOn (fun κ => torusSpinResponse ε g lam n κ v) (Set.Ioi 0) := fun κ hκ κ' hκ' h => by
    obtain ⟨σ, _, h0, -, -, h3⟩ := exists_torusMeasure hε hg hg' lam v
    simp only [h3 κ hκ, h3 κ' hκ']
    exact quotient_antitone h0 hκ hκ' h
  have h0 (κ : ℝ) (hκ : κ ∈ Set.Ioi (0 : ℝ)) := torusSpinResponse_nonneg hε hg hg' lam (zeroWave n) (show 0 < κ from hκ)
  refine ⟨hanti, fun κ hκ κ' hκ' h => Real.rpow_le_rpow (h0 κ' hκ') (hanti _ hκ hκ' h) (by positivity), fun κ hκ κ' hκ' h => ?_⟩
  have hL (κ : ℝ) (hκ : κ ∈ Set.Ioi (0 : ℝ)) : L κ ^ alphaExp ε = torusSpinResponse ε g lam n κ (zeroWave n) := by
    simp only [L, responseLength]
    rw [← Real.rpow_mul (h0 κ hκ), one_div_mul_cancel hα.ne', Real.rpow_one]
  obtain ⟨σ, _, h1, -, -, h3⟩ := exists_torusMeasure hε hg hg' lam (zeroWave n)
  simp only [hL κ hκ, hL κ' hκ', h3 κ hκ, h3 κ' hκ']
  exact mul_quotient_monotone h1 hκ hκ' h

end Phi44Eps.Proofs
