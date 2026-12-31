module

public import Phi44.Proofs.P1.OU.BackwardHeatPieces
public import Phi44.Proofs.P1.OU.SampledCoefficientNorm

/-!
# Uniform Fourier budget along the backward heat profile

Every active Fourier multiplier on an observation interval is between
zero and one. The individual sampling limits in paper line 4950 give a
uniform coefficient budget over the intervals and their closed endpoints.
-/

open Filter MeasureTheory Topology

namespace Phi44.Proofs

/-- The squared Fourier coefficients of the smooth pieces are bounded
by the number of observations times the sum of their squared norms. -/
public theorem ou_heat_piece_budget {ι : Type*} (J : Finset ι) (K : ℕ)
    (t : ℕ → ℝ) (ht : Monotone t) (d : ι → ℝ) (hd : ∀ i ∈ J, 0 ≤ d i)
    (c : ℕ → ι → ℂ) (k : ℕ) {u : ℝ} (hu : u ≤ t (k + 1)) :
    ∑ i ∈ J, ‖ouHeatPiece t K (d i) (fun j => c j i) k u‖ ^ 2 ≤
      (K : ℝ) * ∑ j ∈ Finset.range K, ∑ i ∈ J, ‖c j i‖ ^ 2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range K)]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.mul_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (ou_heat_piece_norm_le t ht K (hd i hi) _ k hu) 2).trans ?_
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.range K) (fun _ => 1) (fun j => ‖c j i‖)

/-- At each observation scale beyond the support bound the Riemann sums
eventually yield a single bound for the sampled profiles on every interval.
The bound is independent of the observation scale and the time. -/
public theorem ou_sampled_heat_budget (h : ℕ → SchwartzTestFn) (K : ℕ)
    {R b : ℝ} (hR : 0 < R) (hband : b < Real.pi * R)
    (hSupport : ∀ l ∈ Finset.range K, ∀ q, ouAngularFourier (h l) q ≠ 0 → euclidNorm q ≤ b)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) (hEven : ∀ n, Even (L n))
    (t : ℕ → ℝ) (ht : Monotone t) :
    let c := fun M l (j : TorusSite (L M)) =>
      (((L M : ℂ) ^ 2)⁻¹ * (R : ℂ)) * ouAngularFourier (h l) (R • torusMomentumBZ j)
    ∀ᶠ M in atTop, ∀ (J : Finset (TorusSite (L M))) (d : TorusSite (L M) → ℝ),
      (∀ j ∈ J, 0 ≤ d j) →
      ∀ k u, u ≤ t (k + 1) →
        R ^ 2 * ∑ j ∈ J, ‖ouHeatPiece t K (d j) (fun l => c M l j) k u‖ ^ 2 ≤
          (K : ℝ) * ∑ l ∈ Finset.range K, ((∫ x, h l x ^ 2) + 1) := by
  intro c
  have hC (l : ℕ) (hl : l ∈ Finset.range K) :
      ∀ᶠ M in atTop, R ^ 2 * ∑ j : TorusSite (L M), ‖c M l j‖ ^ 2 < (∫ x, h l x ^ 2) + 1 :=
    (ou_sampled_coeff_norm_limit (h l) hR hband (hSupport l hl) hL hEven).eventually_lt_const (lt_add_one _)
  filter_upwards [(eventually_all_finset _).mpr hC] with M hM J d hPos k u hu
  have h := mul_le_mul_of_nonneg_left (ou_heat_piece_budget J K t ht d hPos (c M) k hu) (sq_nonneg R)
  refine h.trans ?_
  rw [mul_left_comm (R ^ 2), Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => ?_) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _ => sq_nonneg _)) (sq_nonneg R)).trans ?_
  exact (hM l hl).le

end Phi44.Proofs
