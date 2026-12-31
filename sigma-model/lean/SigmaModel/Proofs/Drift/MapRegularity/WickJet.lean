module

public import SigmaModel.Proofs.Drift.MapRegularity.MixedSlots
public import SigmaModel.Proofs.Drift.MapRegularity.MonomialJet

/-!
# External labels on Wick diagrams for `DriftMapRegularity`

L2264–2271 and L2300. A monomial surviving the Wick contraction has one
linear factor per unpaired slot. Its derivative attaches the external labels
to those slots through a permutation.
-/

@[expose] public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

/-- External directions are assigned only to the surviving slots. -/
def slotJet {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset J) (L : J → E →L[ℝ] ℝ) {m : ℕ} (w : Fin m → E) : ℝ :=
  if h : A.card = m then
    let e : A ≃ Fin m := (Fintype.equivFin A).trans (finCongr (by simpa using h))
    ∑ σ : Equiv.Perm (Fin m), ∏ i, L (e.symm i) (w (σ i))
  else 0

theorem iteratedFDeriv_slotJet {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset J) (L : J → E →L[ℝ] ℝ) {m : ℕ} (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∏ i ∈ A, L i v) 0 w = slotJet A L w := by
  classical
  have he : (fun v => ∏ i ∈ A, L i v) = fun v => ∏ i : A, L i v := by
    funext v
    rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
  rw [he]
  by_cases hm : A.card = m
  · rw [slotJet, dite_eq_left hm]
    exact linear_product_jet _ _ _
  · rw [slotJet, dite_eq_right hm]
    apply linear_product_jet_zero
    simpa only [Fintype.card_coe] using hm

private theorem weighted_slots_smooth {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset J) (L : J → E →L[ℝ] ℝ) (c : ℝ) (m : ℕ) :
    ContDiffAt ℝ m (fun v => c * ∏ i ∈ A, L i v) 0 :=
  contDiffAt_const.mul (contDiffAt_prod fun i _ => (L i).contDiff.contDiffAt)

private theorem derivative_weighted_slots {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset J) (L : J → E →L[ℝ] ℝ) (c : ℝ) {m : ℕ} (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => c * ∏ i ∈ A, L i v) 0 w = c * slotJet A L w := by
  have hs : ContDiffAt ℝ m (fun v => ∏ i ∈ A, L i v) 0 :=
    contDiffAt_prod fun i _ => (L i).contDiff.contDiffAt
  rw [show (fun v => c * ∏ i ∈ A, L i v) = (fun v => c • ∏ i ∈ A, L i v) from rfl,
    iteratedFDeriv_const_smul_apply' (a := c) hs, _root_.smul_apply, smul_eq_mul,
    iteratedFDeriv_slotJet]

/-- Derivative of a finite sum with coefficients independent of the external field. -/
theorem derivative_slot_sum {K J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset K) (A : K → Finset J) (L : K → J → E →L[ℝ] ℝ) (c : K → ℝ)
    {m : ℕ} (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∑ k ∈ F, c k * ∏ i ∈ A k, L k i v) 0 w =
      ∑ k ∈ F, c k * slotJet (A k) (L k) w := by
  rw [iteratedFDeriv_fun_sum_apply
    (fun k _ => weighted_slots_smooth (A k) (L k) (c k) m), _root_.sum_apply]
  exact sum_congr rfl fun k _ => derivative_weighted_slots (A k) (L k) (c k) w

private theorem prod_complement {J : Type*} [DecidableEq J] {A H U : Finset J}
    (hH : H ⊆ A) (hU : U ⊆ H) (f : J → ℝ) :
    (∏ i ∈ A \ H, f i) * (∏ i ∈ H \ U, f i) = ∏ i ∈ A \ U, f i := by
  rw [← sdiff_union_sdiff_cancel hH hU]
  exact (prod_union (disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1)).symm

/-- The expected single vertex, with the mean evaluated at the external field. -/
theorem mixed_moment_as_slot_sum {J κ E : Type*} [LinearOrder J] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A H : Finset J) (hH : H ⊆ A)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) (v : E) :
    (∫ z, mixedSlotProduct A H a (fun i => L i v) z ∂gaussianCoords 0 S) =
      ∑ U ∈ H.powerset, sumWeights (blockWeight S a) U * ∏ i ∈ A \ U, L i v := by
  classical
  rw [mixed_slot_moment S hS, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [← prod_complement hH (mem_powerset.mp hU)]
  ring

theorem differentiated_mixed_moment {J κ E : Type*} [LinearOrder J] [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A H : Finset J) (hH : H ⊆ A)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) {m : ℕ} (w : Fin m → E) :
    iteratedFDeriv ℝ m
        (fun v => ∫ z, mixedSlotProduct A H a (fun i => L i v) z ∂gaussianCoords 0 S) 0 w =
      ∑ U ∈ H.powerset, sumWeights (blockWeight S a) U * slotJet (A \ U) L w := by
  rw [funext (mixed_moment_as_slot_sum S hS A H hH a L)]
  exact derivative_slot_sum _ (A \ ·) (fun _ => L) _ w


open Classical in
/-- Retain the pairings with a covariance joining the two noise subsets. -/
def joiningWeight {J κ : Type*} [LinearOrder J] (S : Matrix κ κ ℝ) (a : J → κ)
    (U V : Finset J) : ℝ :=
  ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
    (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight S a π

theorem mixed_covariance_as_slot_sum {J κ E : Type*} [LinearOrder J] [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A B H G : Finset J)
    (hAB : Disjoint A B) (hH : H ⊆ A) (hG : G ⊆ B)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) (v : E) :
    let μ := gaussianCoords 0 S
    let p := mixedSlotProduct A H a (fun i => L i v)
    let q := mixedSlotProduct B G a (fun i => L i v)
    (∫ z, (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) ∂μ) =
      ∑ U ∈ H.powerset, ∑ V ∈ G.powerset,
        joiningWeight S a U V * ∏ i ∈ (A \ U) ∪ (B \ V), L i v := by
  classical
  dsimp only
  rw [mixed_slot_covariance S hS A B H G (hAB.mono hH hG) a (fun i => L i v)]
  simp only [mul_sum]
  refine sum_congr rfl fun U hU => sum_congr rfl fun V hV => ?_
  rw [prod_union (hAB.mono (sdiff_subset.trans hH) (sdiff_subset.trans hG)),
    prod_union (hAB.mono sdiff_subset sdiff_subset)]
  rw [← prod_complement hH (mem_powerset.mp hU),
    ← prod_complement hG (mem_powerset.mp hV)]
  unfold joiningWeight
  rw [sum_mul]
  exact sum_congr rfl fun π _ => by ring

theorem differentiated_mixed_covariance {J κ E : Type*} [LinearOrder J] [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A B H G : Finset J)
    (hAB : Disjoint A B) (hH : H ⊆ A) (hG : G ⊆ B)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) {m : ℕ} (w : Fin m → E) :
    let μ := gaussianCoords 0 S
    let p (v : E) := mixedSlotProduct A H a (fun i => L i v)
    let q (v : E) := mixedSlotProduct B G a (fun i => L i v)
    iteratedFDeriv ℝ m
        (fun v => ∫ z, (p v z - ∫ x, p v x ∂μ) * (q v z - ∫ x, q v x ∂μ) ∂μ) 0 w =
      ∑ U ∈ H.powerset, ∑ V ∈ G.powerset,
        joiningWeight S a U V * slotJet ((A \ U) ∪ (B \ V)) L w := by
  classical
  dsimp only
  rw [funext (mixed_covariance_as_slot_sum S hS A B H G hAB hH hG a L)]
  rw [iteratedFDeriv_fun_sum_apply (fun U _ => ContDiffAt.sum fun V _ =>
    weighted_slots_smooth _ L (joiningWeight S a U V) m), _root_.sum_apply]
  exact sum_congr rfl fun U _ => derivative_slot_sum _ (fun V => (A \ U) ∪ (B \ V))
    (fun _ => L) _ w

end

end SigmaModel.DriftMapRegularity
