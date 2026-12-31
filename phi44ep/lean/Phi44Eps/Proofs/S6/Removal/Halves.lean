module

public import Phi44Eps.Defs.S6.Signs
public import Phi44Eps.Proofs.S6.Removal.FreePairs
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Hitting a set with one current or with two (paper, Step 2 of the proof of Lemma 6.3, lines 1419–1430)

`ρ(w,𝒯)` is the probability that the cluster of `w` in the sum of two independent currents without sources meets `𝒯`; for `ρ'(w,𝒯)` one of the currents lives on
`𝒱 ∖ 𝒯`. The target is `ρ ≤ 2ρ'` (e.bubble.halves). By `sq_freePairs` and the Cauchy–Schwarz inequality `(1 - ρ')² ≤ 1 - ρ`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.SetRemoval

open _root_.Phi44Eps.Proofs.TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

private theorem halves_real {Z Z' A A' B B' D D' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') (hA : 0 ≤ A) (hD' : 0 ≤ D') (hcs : B ^ 2 ≤ A * D)
    (e₁ : A + A' = Z * Z) (e₂ : B + B' = Z * Z') (e₃ : D + D' = Z' * Z') : (Z ^ 2)⁻¹ * A' ≤ 2 * ((Z * Z')⁻¹ * B') := by
  have h1 : B ^ 2 ≤ A * (Z' * Z') := hcs.trans (mul_le_mul_of_nonneg_left (by linarith only [e₃, hD']) hA)
  have h2 : (B / (Z * Z')) ^ 2 ≤ A / Z ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc B ^ 2 * Z ^ 2 ≤ A * (Z' * Z') * Z ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = A * (Z * Z') ^ 2 := by ring
  have h3 : (Z ^ 2)⁻¹ * A' = 1 - A / Z ^ 2 := by
    rw [eq_sub_of_add_eq' e₁]
    field_simp
  have h4 : (Z * Z')⁻¹ * B' = 1 - B / (Z * Z') := by
    rw [eq_sub_of_add_eq' e₂]
    field_simp
  rw [h3, h4]
  linarith only [h2, sq_nonneg (1 - B / (Z * Z'))]

/-- (e.bubble.halves): `ρ ≤ 2ρ'`, for the sums over currents. -/
theorem hit_le_two_mul_hit (hJ : IsFerromagnetic J) (T : Finset V) (w : V) :
    (currentPartition J ^ 2)⁻¹ * freePairs J J (fun m => ¬ Disjoint (m.cluster w) T) ≤ 2 * hitProbability J T w := by
  rw [hitProbability, tsum_hitTerm]
  have hF := cutMatrix_isFerromagnetic hJ T
  have hcs : freePairs J (cutMatrix J T) (fun m => Disjoint (m.cluster w) T) ^ 2 ≤
      freePairs J J (fun m => Disjoint (m.cluster w) T) * freePairs (cutMatrix J T) (cutMatrix J T) fun m => Disjoint (m.cluster w) T := by
    classical
    rw [freePairs_disjoint hJ.1 hF.1, freePairs_disjoint hJ.1 hJ.1, freePairs_disjoint hF.1 hF.1]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun U _ => freePairs_nonneg hJ hJ _) (fun U _ => freePairs_nonneg hF hF _)
      fun U hU => (sq_freePairs hJ.1 hF.1 w (mem_filter.1 hU).2).le
  exact halves_real (currentPartition_pos hJ.1) (currentPartition_pos hF.1) (freePairs_nonneg hJ hJ _) (freePairs_nonneg hF hF _) hcs
    (freePairs_add_not hJ.1 hJ.1 fun m => Disjoint (m.cluster w) T)
    (freePairs_add_not hJ.1 hF.1 fun m => Disjoint (m.cluster w) T) (freePairs_add_not hF.1 hF.1 fun m => Disjoint (m.cluster w) T)

end Phi44Eps.Proofs.SetRemoval
