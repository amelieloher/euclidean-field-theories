module

public import Phi44.Proofs.P1.OU.BackwardHeatTestFamily
public import Phi44.Proofs.P1.OU.BackwardHeatBudget
import Phi44.Proofs.S1011.Cov.MomentumGeometry

/-!
# Band and budget for the sampled heat profile

Clamping the heat rates outside the support leaves the sampled profile
unchanged. This gives bounds independent of the scale and torus volume.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

/-- All sampled modes outside the supported band may use a bounded
extension of the heat rate. -/
public theorem ou_sampled_heat_piece_bounded_rate (t : ℕ → ℝ) (K : ℕ) {κ B : ℝ}
    (hκ : 0 ≤ κ)
    (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn)
    (hSupport : ∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ B)
    (hv : ∀ k s q, ouAngularFourier (v k s) q =
      ouHeatPiece t K (κ * euclidNorm q ^ 2) (fun j => ouAngularFourier (f j) q) k s)
    {R : ℝ} (hR : 0 < R) {L : ℕ} [NeZero L] (k : ℕ) (s : ℝ) (i : TorusSite L) :
    let d := κ * (R * euclidNorm (torusMomentumBZ i)) ^ 2
    ouSampledCoeff (v k s) R i =
      ouHeatPiece t K (min d (κ * B ^ 2)) (fun j => ouSampledCoeff (f j) R i) k s := by
  intro d
  rw [ou_sampled_heat_piece_coeff t K κ f v hv hR]
  by_cases hb : R * euclidNorm (torusMomentumBZ i) ≤ B
  · rw [min_eq_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold euclidNorm; positivity) hb 2) hκ)]
  · have hzero (j : ℕ) (hj : j ∈ Finset.range K) : ouSampledCoeff (f j) R i = 0 := by
      unfold ouSampledCoeff
      apply mul_eq_zero_of_right
      by_contra hq
      have hh := hSupport j hj _ hq
      rw [covariance_euclidNorm_smul, abs_of_pos hR] at hh
      exact hb hh
    unfold ouHeatPiece
    exact Finset.sum_congr rfl fun j hj => by
      simp only [hzero j (Finset.mem_filter.mp hj).1, smul_zero]

/-- At fixed scale the combined coefficient budget is eventually
bounded by a constant depending only on the tests and their number. -/
public theorem ou_sampled_heat_base_budget (f : ℕ → SchwartzTestFn) (K : ℕ)
    {R B : ℝ} (hR : 0 < R) (hband : B < Real.pi * R)
    (hSupport : ∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ B)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) (hEven : ∀ n, Even (L n)) :
    ∀ᶠ M in atTop, R ^ 2 * K * ∑ j ∈ Finset.range K, ∑ i : TorusSite (L M),
      ‖ouSampledCoeff (f j) R i‖ ^ 2 ≤ (K : ℝ) * ∑ j ∈ Finset.range K, ((∫ x, f j x ^ 2) + 1) := by
  have hC (j : ℕ) (hj : j ∈ Finset.range K) :
      ∀ᶠ M in atTop, R ^ 2 * ∑ i : TorusSite (L M), ‖ouSampledCoeff (f j) R i‖ ^ 2 <
        (∫ x, f j x ^ 2) + 1 :=
    (ou_sampled_coeff_norm_limit (f j) hR hband (hSupport j hj) hL hEven).eventually_lt_const
      (lt_add_one _)
  filter_upwards [(eventually_all_finset _).mpr hC] with M hM
  rw [mul_comm (R ^ 2) (K : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => (hM j hj).le

/-- The heat pieces have the same Fourier support as the list of tests. -/
public theorem ou_backward_heat_piece_support (t : ℕ → ℝ) (K : ℕ) (κ : ℝ)
    (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn) (S : Set (Fin 4 → ℝ))
    (hSupport : ∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → q ∈ S)
    (hv : ∀ k s q, ouAngularFourier (v k s) q =
      ouHeatPiece t K (κ * euclidNorm q ^ 2) (fun j => ouAngularFourier (f j) q) k s)
    (k : ℕ) (s : ℝ) (q : Fin 4 → ℝ) (hq : ouAngularFourier (v k s) q ≠ 0) : q ∈ S := by
  by_contra hn
  apply hq
  rw [hv]
  exact Finset.sum_eq_zero fun j hj => by
    have hz : ouAngularFourier (f j) q = 0 := by
      by_contra hnj
      exact hn (hSupport j (Finset.mem_filter.mp hj).1 q hnj)
    simp only [hz, smul_zero]

end Phi44.Proofs
