module

public import Phi44.Proofs.P1.Couple.GridBudget
public import Phi44.Proofs.P1.Couple.TorusPairing

/-! Passing from the torus wave budget to every lattice test, including the
normalization and the summation over the zero mode at paper lines 3348–3352. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ENNReal

private theorem pairing_square_integrable {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (hμ : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 μ)
    (v : Site →₀ ℝ) :
    Integrable (fun φ => finsuppPairing v (periodize N φ) ^ 2) μ := by
  apply MemLp.integrable_sq
  unfold finsuppPairing Finsupp.sum
  exact memLp_finsetSum _ fun x _ => (hμ (fun i => (x i : ZMod N))).const_mul (v x)

/-- A sequence of stationary torus differences with the wave budget
of `e.torus` has the tested cost upper bound in line 3354. -/
public theorem coupling_periodic_cost_upper {b Q : ℕ} [NeZero b] [NeZero Q]
    (hb : 1 < b) (hQ : Even Q) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone)
    (μ : (M : ℕ) → Measure (TorusField (Q * b ^ M)))
    (hL : ∀ᶠ M in atTop, ∀ x, MemLp (fun φ => φ x) 2 (μ M))
    (hshift : ∀ᶠ M in atTop, ∀ x y, (∫ φ, φ x * φ (y + x) ∂μ M) = ∫ φ, φ 0 * φ y ∂μ M)
    (hWave : ∀ᶠ M in atTop, ∀ j : TorusSite (Q * b ^ M),
      let ω := omegaSymbol (torusMomentum j)
      let ρ := (Real.sqrt (ω + (((b ^ M : ℕ) : ℝ)⁻¹) ^ 2))⁻¹
      (∫ φ, ‖wave j φ‖ ^ 2 ∂μ M) ≤ C * (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2)
    (v : Site →₀ ℝ) :
    let B := C * (1 + Real.log (1 + (Q : ℝ))) ^ 2 * (2 * Real.pi)⁻¹ ^ 4
    ∀ ε > 0, ∀ᶠ M in atTop,
      (∫⁻ φ, ENNReal.ofReal (finsuppPairing v (periodize (Q * b ^ M) φ) ^ 2) ∂μ M) ≤
        ENNReal.ofReal B * (∫⁻ p in brillouinZone, ENNReal.ofReal (coupling_testWeight g v p)) +
          ENNReal.ofReal ε := by
  intro B ε hε
  have he : 0 < ε / (C + 1) := by positivity
  have hcut := coupling_cutoff_grid_upper hb hQ hg hg₁ v hω _ he
  filter_upwards [hL, hshift, hWave, hcut] with M hL hshift hWave hcut
  let N := Q * b ^ M
  let W (j : TorusSite N) :=
    let ω := omegaSymbol (torusMomentum j)
    let ρ := (Real.sqrt (ω + (((b ^ M : ℕ) : ℝ)⁻¹) ^ 2))⁻¹
    ‖latticeFourier v (torusMomentumBZ j)‖ ^ 2 * (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2
  have hI : ∀ x y, Integrable (fun φ => φ x * φ y) (μ M) :=
    fun x y => (hL x).integrable_mul (hL y)
  have hc : C * (ε / (C + 1)) ≤ ε := by
    calc
      _ = ε * (C / (C + 1)) := by ring
      _ ≤ _ := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one))
  have hs : (∫ φ, finsuppPairing v (periodize N φ) ^ 2 ∂μ M) ≤
      B * (∫ p in brillouinZone, coupling_testWeight g v p) + ε := by
    rw [coupling_stationary_periodic_pairing (μ M) hI hshift v]
    calc
      _ ≤ (N : ℝ)⁻¹ ^ 4 * (∑ j, C * W j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun j _ => ?_
        change _ ≤ C * (‖latticeFourier v (torusMomentumBZ j)‖ ^ 2 * _)
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hWave j) (sq_nonneg _)
      _ = C * ((N : ℝ)⁻¹ ^ 4 * ∑ j, W j) := by rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ _ := by
        change (N : ℝ)⁻¹ ^ 4 * ∑ j, W j ≤ _ at hcut
        have h := mul_le_mul_of_nonneg_left hcut hC
        dsimp only [B]
        rw [mul_add] at h
        linarith only [h, hc]
  have hwpos : ∀ p : Fin 4 → ℝ, 0 ≤ coupling_testWeight g v p := by
    intro p
    have hω : 0 ≤ latticeSymbol p :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _))
    unfold coupling_testWeight
    positivity
  have hWi := coupling_testWeight_integrable_of_inverse hg v hω
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hWni := integral_nonneg_of_ae (Eventually.of_forall hwpos : ∀ᵐ p ∂volume.restrict brillouinZone,
    0 ≤ coupling_testWeight g v p)
  rw [← ofReal_integral_eq_lintegral_ofReal (pairing_square_integrable _ hL v)
    (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hWi (Eventually.of_forall hwpos),
    ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (mul_nonneg hB hWni) hε.le]
  exact ENNReal.ofReal_le_ofReal hs

end Phi44.Proofs
