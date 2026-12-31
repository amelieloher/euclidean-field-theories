module

public import Phi44.Defs.S7.Torus
import Phi44.Proofs.S12.Locality.Bonds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localization of a finite quadratic form

The squared partition identity from paper line 4195 rewrites the sum of
localized quadratic forms as the tested equation plus a bond error.
-/

open Finset

namespace Phi44.Proofs

variable {X I : Type*} [Fintype X]

/-- For a symmetric matrix, averaging the two endpoint weights in the bond term
is equivalent to using just its first endpoint. -/
public theorem locality_symmetric_pair_sum (M : X → X → ℝ)
    (hM : ∀ i j, M i j = M j i) (w : X → ℝ) :
    (∑ i, ∑ j, ((w i + w j) / 2) * M i j) = ∑ i, w i * ∑ j, M i j := by
  have he (i j : X) : ((w i + w j) / 2) * M i j =
      (w i * M i j + w j * M i j) / 2 := by ring
  have hf : (∑ i, ∑ j, w j * M i j) = ∑ i, ∑ j, w i * M i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hM j i]
  simp_rw [he, ← sum_div, sum_add_distrib, hf, ← mul_sum]
  ring

/-- The spatial cutoff estimate for a quadratic form with nonpositive
off-diagonal coefficients times the correlations of the unknown. -/
public theorem locality_ims_bound (S : Finset I) (M A P : X → X → ℝ)
    (E N ρ : X → ℝ) (χ : I → X → ℝ) (T : Finset X) {s K D : ℝ} (hK : 0 ≤ K)
    (hM : ∀ i j, M i j = M j i)
    (hA : ∀ i j, 0 ≤ A i j) (hAs : ∀ i j, A i j = A j i)
    (hDegree : ∀ i, ∑ j, A i j ≤ D) (hN : ∀ i, 0 ≤ N i)
    (hP : ∀ i j, P i j ≤ (N i + N j) / 2)
    (hOff : ∀ i j, i ≠ j → M i j = -(A i j * P i j))
    (hχ : ∀ i, ∑ a ∈ S, χ a i ^ 2 = ρ i ^ 2)
    (hEq : ∀ i, ρ i ≠ 0 → E i + ∑ j, M i j = -s * N i)
    (hPos : ∀ a ∈ S, 0 ≤ (∑ i, χ a i ^ 2 * E i) + ∑ i, ∑ j, χ a i * χ a j * M i j)
    (hVar : ∀ i j, A i j ≠ 0 → (∑ a ∈ S, (χ a i - χ a j) ^ 2) / 2 ≤ K)
    (hBand : ∀ i j, A i j ≠ 0 → (∑ a ∈ S, (χ a i - χ a j) ^ 2) ≠ 0 → i ∈ T ∧ j ∈ T) :
    s * (∑ i, ρ i ^ 2 * N i) ≤ D * K * ∑ i ∈ T, N i := by
  classical
  let w (i j : X) := (∑ a ∈ S, (χ a i - χ a j) ^ 2) / 2
  have hw (i j : X) : 0 ≤ w i j :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hwself (i : X) : w i i = 0 := by simp [w]
  have hsum3 (a : I → X → X → ℝ) :
      (∑ k ∈ S, ∑ i, ∑ j, a k i j) = ∑ i, ∑ j, ∑ k ∈ S, a k i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hsum : (∑ a ∈ S, ((∑ i, χ a i ^ 2 * E i) + ∑ i, ∑ j, χ a i * χ a j * M i j)) =
      -s * (∑ i, ρ i ^ 2 * N i) + ∑ i, ∑ j, A i j * w i j * P i j := by
    have hDiag : (∑ a ∈ S, ∑ i, χ a i ^ 2 * E i) = ∑ i, ρ i ^ 2 * E i := by
      rw [sum_comm]
      simp_rw [← sum_mul, hχ]
    have hOffSum : (∑ i, ∑ j, w i j * M i j) =
        -(∑ i, ∑ j, A i j * w i j * P i j) := by
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases he : i = j
      · subst j
        simp [hwself]
      · rw [hOff i j he]
        ring
    simp_rw [sum_add_distrib, hDiag, hsum3, ← sum_mul,
      fun i j => locality_partition_product S (fun a => χ a i) (fun a => χ a j), hχ]
    change (∑ i, ρ i ^ 2 * E i) + (∑ i, ∑ j, ((ρ i ^ 2 + ρ j ^ 2) / 2 - w i j) * M i j) = _
    simp_rw [sub_mul, sum_sub_distrib]
    rw [locality_symmetric_pair_sum M hM (fun i => ρ i ^ 2), hOffSum, sub_neg_eq_add, ← add_assoc,
      ← sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add]
    by_cases hz : ρ i = 0
    · simp [hz]
    · rw [hEq i hz]
      ring
  have hloc := sum_nonneg (s := S) (fun a ha => hPos a ha)
  rw [hsum] at hloc
  let n (i : X) := if i ∈ T then N i else 0
  have hn (i : X) : 0 ≤ n i := by dsimp [n]; split_ifs; exacts [hN i, le_rfl]
  have hbound (i j : X) : A i j * w i j * P i j ≤ A i j * (K * ((n i + n j) / 2)) := by
    by_cases hz : A i j = 0
    · simp [hz]
    · by_cases hwz : w i j = 0
      · simpa only [hwz, mul_zero, zero_mul] using
          mul_nonneg (hA i j) (mul_nonneg hK (div_nonneg (add_nonneg (hn i) (hn j)) (by norm_num)))
      · have hb := hBand i j hz (fun h => hwz (by simp [w, h]))
        have hp : P i j ≤ (n i + n j) / 2 := by simpa only [n, hb.1, hb.2, ite_true] using hP i j
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hp (hw i j)).trans
            (mul_le_mul_of_nonneg_right (hVar i j hz)
              (div_nonneg (add_nonneg (hn i) (hn j)) (by norm_num)))) (hA i j)
  have hDeg : (∑ i, ∑ j, A i j * (K * ((n i + n j) / 2))) ≤ D * K * ∑ i, n i := by
    have hleft : (∑ i, ∑ j, A i j * n i) ≤ D * ∑ i, n i := by
      simp_rw [← sum_mul, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hDegree i) (hn i)
    have hright : (∑ i, ∑ j, A i j * n j) ≤ D * ∑ i, n i := by
      rw [sum_comm]
      simp_rw [fun i j => hAs j i]
      exact hleft
    have he (i j : X) :
        A i j * (K * ((n i + n j) / 2)) =
          (K / 2) * (A i j * n i + A i j * n j) := by ring
    simp_rw [he, ← mul_sum, sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by positivity)).trans_eq (by ring)
  have hb := (sum_le_sum fun i _ => sum_le_sum fun j _ => hbound i j).trans hDeg
  have hn' : ∑ i, n i = ∑ i ∈ T, N i := by
    have hfilter : (univ : Finset X).filter (· ∈ T) = T := by ext i; simp
    rw [← hfilter, sum_filter]
  rw [hn'] at hb
  linarith only [hloc, hb]

end Phi44.Proofs
