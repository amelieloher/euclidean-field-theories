module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Connected
import SigmaModel.Proofs.Bg.Gauss2.Wick.PartitionSum

/-!
# Shifted Wick moments for `DriftMapRegularity`

L2257–2262 and L2300. Expanding the mean on numbered slots and centering
products leaves exactly the covariance pairings that join the two factors.

Adapted within sigma-model from `Proofs/Drift/MapFolding/GaussianSlots.lean`,
`WickCancellation.lean`, `ShiftedCovariance.lean` and `Pairings.lean`.

-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

theorem shifted_coord_moment {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : Finset J) (a : J → κ) (v : J → ℝ) :
    (∫ z, ∏ j ∈ A, (z (a j) + v j) ∂gaussianCoords 0 S) =
      ∑ U ∈ A.powerset, (∏ j ∈ A \ U, v j) *
        sumWeights (blockWeight S a) U := by
  classical
  have he (z : κ → ℝ) : (∏ j ∈ A, (z (a j) + v j)) =
      ∑ U ∈ A.powerset, (∏ j ∈ A \ U, v j) * ∏ j ∈ U, z (a j) := by
    rw [prod_add]
    exact sum_congr rfl fun U _ => mul_comm _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun U _ => (integrable_coordProduct S a U).const_mul _)]
  apply sum_congr rfl
  intro U _
  rw [integral_const_mul]
  exact congrArg (_ * ·) (moment S hS a U)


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


open Classical in
private theorem centered_shifted_product {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ)
    (A : Finset J) (a : J → κ) (v : J → ℝ) (z : κ → ℝ) :
    let μ := gaussianCoords 0 S
    let p (x : κ → ℝ) := ∏ j ∈ A, (x (a j) + v j)
    let q (U : Finset J) (x : κ → ℝ) := ∏ j ∈ U, x (a j)
    p z - (∫ x, p x ∂μ) =
      ∑ U ∈ A.powerset, (∏ j ∈ A \ U, v j) * (q U z - (∫ x, q U x ∂μ)) := by
  classical
  intro μ p q
  let c (U : Finset J) := ∏ j ∈ A \ U, v j
  have hp (x : κ → ℝ) : p x = ∑ U ∈ A.powerset, c U * q U x := by
    change (∏ j ∈ A, (x (a j) + v j)) = _
    rw [prod_add]
    exact sum_congr rfl fun U _ => mul_comm _ _
  rw [hp z]
  have hi : ∫ x, p x ∂μ = ∑ U ∈ A.powerset, c U * (∫ x, q U x ∂μ) := by
    simp_rw [hp]
    rw [integral_finsetSum _ (fun U _ => (integrable_coordProduct S a U).const_mul _)]
    exact sum_congr rfl fun U _ => integral_const_mul _ _
  rw [hi, ← sum_sub_distrib]
  exact sum_congr rfl fun U _ => (mul_sub _ _ _).symm

open Classical in
/-- The covariance of two shifted products is a finite sum of connected Wick terms. -/
theorem shifted_coord_covariance {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A B : Finset J) (hAB : Disjoint A B) (a : J → κ) (v : J → ℝ) :
    let μ := gaussianCoords 0 S
    let p (x : κ → ℝ) := ∏ j ∈ A, (x (a j) + v j)
    let q (x : κ → ℝ) := ∏ j ∈ B, (x (a j) + v j)
    (∫ z, (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) ∂μ) =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset,
        (∏ j ∈ (A \ U) ∪ (B \ V), v j) *
        ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
          (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight S a π := by
  classical
  intro μ p q
  let vA (U : Finset J) := ∏ j ∈ A \ U, v j
  let vB (V : Finset J) := ∏ j ∈ B \ V, v j
  let f (U : Finset J) (z : κ → ℝ) := ∏ j ∈ U, z (a j)
  let g (U : Finset J) (z : κ → ℝ) := f U z - ∫ x, f U x ∂μ
  have hset (U V : Finset J) (hU : U ∈ A.powerset) (hV : V ∈ B.powerset) :
      Disjoint U V := hAB.mono (mem_powerset.mp hU) (mem_powerset.mp hV)
  have hprod (z : κ → ℝ) : (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset, (vA U * vB V) * (g U z * g V z) := by
    rw [centered_shifted_product S A a v z, centered_shifted_product S B a v z,
      sum_mul]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun V _ => by
      change (vA U * g U z) * (vB V * g V z) = _
      ring
  have hi (U V : Finset J) (hU : U ∈ A.powerset) (hV : V ∈ B.powerset) :
      Integrable (fun z => (vA U * vB V) * (g U z * g V z)) μ :=
    (centered_coord_pair S hS U V (hset U V hU hV) a).1.const_mul _
  simp_rw [hprod]
  rw [integral_finsetSum A.powerset (fun U hU =>
    integrable_finsetSum _ (fun V hV => hi U V hU hV))]
  refine sum_congr rfl fun U hU => ?_
  rw [integral_finsetSum _ (fun V hV => hi U V hU hV)]
  refine sum_congr rfl fun V hV => ?_
  rw [integral_const_mul, (centered_coord_pair S hS U V (hset U V hU hV) a).2,
    prod_union (hAB.mono sdiff_subset sdiff_subset)]


/-- Expand a variance before applying the two-group Wick formula to each
centred monomial product. -/
theorem variance_sum {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) (c : A → ℝ) (p : A → Ω → ℝ) (hp : ∀ a, Integrable (p a) μ)
    (hprod : ∀ a b, Integrable (fun x =>
      (p a x - ∫ y, p a y ∂μ) * (p b x - ∫ y, p b y ∂μ)) μ) :
    let f (x : Ω) := ∑ a, c a * p a x
    (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) =
      ∑ a, ∑ b, (c a * c b) * ∫ x, (p a x - ∫ y, p a y ∂μ) * (p b x - ∫ y, p b y ∂μ) ∂μ :=
  by
    classical
    intro f
    let q (a : A) (x : Ω) := p a x - ∫ y, p a y ∂μ
    have hmean : (∫ y, f y ∂μ) = ∑ a, c a * ∫ y, p a y ∂μ := by
      unfold f
      rw [integral_finsetSum _ (fun a _ => (hp a).const_mul (c a))]
      simp only [integral_const_mul]
    have hcenter (x : Ω) : f x - ∫ y, f y ∂μ = ∑ a, c a * q a x := by
      rw [hmean]
      simp only [f, q, mul_sub, Finset.sum_sub_distrib]
    let product (a b : A) (x : Ω) := (c a * c b) * (q a x * q b x)
    have hmul (a b : A) : Integrable (product a b) μ := (hprod a b).const_mul (c a * c b)
    have hsq (x : Ω) : (∑ a, c a * q a x) ^ 2 = ∑ a, ∑ b, product a b x := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold product
      ring
    simp only [hcenter, hsq]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hmul a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => hmul a b)]
    simp only [product, q, integral_const_mul]


end SigmaModel.DriftMapRegularity
