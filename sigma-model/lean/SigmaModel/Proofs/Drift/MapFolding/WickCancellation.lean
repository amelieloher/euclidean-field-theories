module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Moments
import SigmaModel.Proofs.Bg.Gauss2.Wick.PartitionSum

/-!
# Disconnected pairings at L2300 and L2435

The covariance of two labelled products is the sum over pairings
with a joining part. The two sets can omit any of the original labels.
-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapFold

open Bg Bg.WickPairings

open Classical in
private theorem disconnected_partition_sum {J : Type*} [DecidableEq J]
    (A B : Finset J) (hAB : Disjoint A B) (w : Finset J → ℝ) :
    sumWeights w A * sumWeights w B =
      ∑ π ∈ ((univ : Finset (Finpartition (A ∪ B))).filter IsPairing).filter
        (fun π => ∀ b ∈ π.parts, b ⊆ A ∨ b ⊆ B), ∏ b ∈ π.parts, w b := by
  classical
  let u (b : Finset J) := if b.card = 2 then w b else 0
  have hs := partitionSum_split u u (s := A ∪ B) (t := A) subset_union_left
  rw [union_sdiff_cancel_left hAB] at hs
  change _ = partitionSum u A * partitionSum u B at hs
  rw [← partitionSum_pairs w A, ← partitionSum_pairs w B, ← hs]
  have he : partitionSum (fun b => (if b ⊆ A then u b else 0) +
        (if b ⊆ B then u b else 0)) (A ∪ B) =
      partitionSum (fun b => if b.card = 2 ∧ (b ⊆ A ∨ b ⊆ B) then w b else 0)
        (A ∪ B) := by
    apply partitionSum_congr
    intro b _ hn
    obtain ⟨j, hj⟩ := hn
    by_cases ha : b ⊆ A
    · have hb : ¬ b ⊆ B := fun h => Finset.disjoint_left.mp hAB (ha hj) (h hj)
      simp only [ha, hb, ite_true, ite_false, add_zero, true_or, and_true, u]
    · by_cases hb : b ⊆ B <;> simp [ha, hb, u]
  rw [he, partitionSum_filter]
  have hfilter :
      (univ : Finset (Finpartition (A ∪ B))).filter
        (fun π => ∀ b ∈ π.parts, b.card = 2 ∧ (b ⊆ A ∨ b ⊆ B)) =
      ((univ : Finset (Finpartition (A ∪ B))).filter IsPairing).filter
        (fun π => ∀ b ∈ π.parts, b ⊆ A ∨ b ⊆ B) := by
    apply Finset.ext
    intro π
    simp only [mem_filter, mem_univ, true_and, IsPairing]
    exact ⟨fun h => ⟨fun b hb => (h b hb).1, fun b hb => (h b hb).2⟩,
      fun h b hb => ⟨h.1 b hb, h.2 b hb⟩⟩
  rw [hfilter]

open Classical in
theorem joined_pairing_sum {J : Type*} [DecidableEq J]
    (A B : Finset J) (hAB : Disjoint A B) (w : Finset J → ℝ) :
    sumWeights w (A ∪ B) - sumWeights w A * sumWeights w B =
      ∑ π ∈ ((univ : Finset (Finpartition (A ∪ B))).filter IsPairing).filter
        (fun π => ¬ ∀ b ∈ π.parts, b ⊆ A ∨ b ⊆ B), ∏ b ∈ π.parts, w b := by
  rw [disconnected_partition_sum A B hAB w]
  unfold sumWeights
  rw [← sum_filter_add_sum_filter_not _ (fun π : Finpartition (A ∪ B) =>
    ∀ b ∈ π.parts, b ⊆ A ∨ b ⊆ B)]
  ring

open Classical in
theorem centered_coord_pair {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A B : Finset J) (hAB : Disjoint A B) (a : J → κ) :
    let μ := gaussianCoords 0 S
    let p (z : κ → ℝ) := ∏ j ∈ A, z (a j)
    let q (z : κ → ℝ) := ∏ j ∈ B, z (a j)
    Integrable (fun z => (p z - ∫ w, p w ∂μ) * (q z - ∫ w, q w ∂μ)) μ ∧
    (∫ z, (p z - ∫ w, p w ∂μ) * (q z - ∫ w, q w ∂μ) ∂μ) =
      ∑ π ∈ ((univ : Finset (Finpartition (A ∪ B))).filter IsPairing).filter
        (fun π => ¬ ∀ b ∈ π.parts, b ⊆ A ∨ b ⊆ B), pairingWeight S a π := by
  intro μ p q
  let x := ∫ w, p w ∂μ
  let y := ∫ w, q w ∂μ
  have hp : Integrable p μ := integrable_coordProduct S a A
  have hq : Integrable q μ := integrable_coordProduct S a B
  have hprod (z : κ → ℝ) : p z * q z = ∏ j ∈ A ∪ B, z (a j) := (prod_union hAB).symm
  have hpq : Integrable (fun z => p z * q z) μ := by
    simpa only [hprod] using integrable_coordProduct S a (A ∪ B)
  have he (z : κ → ℝ) : (p z - x) * (q z - y) =
      ((p z * q z - y * p z) - x * q z) + x * y := by ring
  have hleft₁ : Integrable (fun z => p z * q z - y * p z) μ := hpq.sub (hp.const_mul y)
  have hleft : Integrable (fun z => p z * q z - y * p z - x * q z) μ :=
    hleft₁.sub (hq.const_mul x)
  have hconst : Integrable (fun _ : κ → ℝ => x * y) μ := integrable_const _
  refine ⟨(hleft.add hconst).congr (Filter.Eventually.of_forall fun z => (he z).symm), ?_⟩
  change (∫ z, (p z - x) * (q z - y) ∂μ) = _
  simp_rw [he]
  rw [integral_add hleft hconst, integral_sub hleft₁ (hq.const_mul x),
    integral_sub hpq (hp.const_mul y), integral_const_mul, integral_const_mul, integral_const]
  have : IsProbabilityMeasure μ := WickStep.coordsProbability _ _
  simp only [probReal_univ, one_smul]
  change (∫ z, p z * q z ∂μ) - y * x - x * y + x * y = _
  have hcancel : ∀ u : ℝ, u - y * x - x * y + x * y = u - x * y := by intro u; ring
  rw [hcancel]
  simp only [hprod, x, y, p, q, μ]
  rw [moment S hS a (A ∪ B), moment S hS a A, moment S hS a B]
  exact joined_pairing_sum A B hAB (blockWeight S a)

end SigmaModel.DriftMapFold
