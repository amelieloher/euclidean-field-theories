module

public import SigmaModel.Proofs.Drift.MapRegularity.ShiftedMoments
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step

/-!
# Fine and coarse slots in the Wick expansion for `DriftMapRegularity`

L2257–2262 and L2300. Coarse slots are deterministic. The Gaussian subsets of
one or two vertices run only over the fine slots of their shapes.
-/

@[expose] public section

open Finset MeasureTheory MvPolynomial

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

def mixedSlotProduct {J κ : Type*} [DecidableEq J] (A H : Finset J)
    (a : J → κ) (v : J → ℝ) (z : κ → ℝ) : ℝ :=
  (∏ i ∈ A \ H, v i) * ∏ i ∈ H, (z (a i) + v i)

theorem mixedSlotProduct_eq {J κ : Type*} [DecidableEq J] (A H : Finset J) (hH : H ⊆ A)
    (a : J → κ) (v : J → ℝ) (z : κ → ℝ) :
    mixedSlotProduct A H a v z = ∏ i ∈ A, (if i ∈ H then z (a i) + v i else v i) := by
  classical
  unfold mixedSlotProduct
  rw [← prod_sdiff hH]
  congr 1
  · exact prod_congr rfl fun i hi => (ite_eq_right (mem_sdiff.mp hi).2).symm
  · exact prod_congr rfl fun i hi => (ite_eq_left hi).symm

theorem mixed_slot_moment {J κ : Type*} [LinearOrder J] [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A H : Finset J) (a : J → κ) (v : J → ℝ) :
    (∫ z, mixedSlotProduct A H a v z ∂gaussianCoords 0 S) =
      (∏ i ∈ A \ H, v i) * ∑ U ∈ H.powerset, (∏ i ∈ H \ U, v i) *
        sumWeights (blockWeight S a) U := by
  classical
  unfold mixedSlotProduct
  rw [integral_const_mul, shifted_coord_moment S hS]

open Classical in
theorem mixed_slot_covariance {J κ : Type*} [LinearOrder J] [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A B H G : Finset J) (hHG : Disjoint H G)
    (a : J → κ) (v : J → ℝ) :
    let μ := gaussianCoords 0 S
    let p := mixedSlotProduct A H a v
    let q := mixedSlotProduct B G a v
    (∫ z, (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) ∂μ) =
      ((∏ i ∈ A \ H, v i) * (∏ i ∈ B \ G, v i)) *
        ∑ U ∈ H.powerset, ∑ V ∈ G.powerset,
          (∏ i ∈ (H \ U) ∪ (G \ V), v i) *
          ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
            (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight S a π := by
  classical
  dsimp only
  let c := ∏ i ∈ A \ H, v i
  let d := ∏ i ∈ B \ G, v i
  let P (z : κ → ℝ) := ∏ i ∈ H, (z (a i) + v i)
  let Q (z : κ → ℝ) := ∏ i ∈ G, (z (a i) + v i)
  let μ := gaussianCoords 0 S
  have he (z : κ → ℝ) :
      (mixedSlotProduct A H a v z - ∫ x, mixedSlotProduct A H a v x ∂μ) *
        (mixedSlotProduct B G a v z - ∫ x, mixedSlotProduct B G a v x ∂μ) =
        (c * d) * ((P z - ∫ x, P x ∂μ) * (Q z - ∫ x, Q x ∂μ)) := by
    change (c * P z - ∫ x, c * P x ∂μ) * (d * Q z - ∫ x, d * Q x ∂μ) = _
    rw [integral_const_mul, integral_const_mul]
    ring
  calc
    _ = ∫ z, (c * d) * ((P z - ∫ x, P x ∂μ) * (Q z - ∫ x, Q x ∂μ)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := (integral_const_mul _ _).trans
      (congrArg (fun x => (c * d) * x) (shifted_coord_covariance S hS H G hHG a v))

private def slotPolynomial {J κ : Type*} [DecidableEq J] (A H : Finset J)
    (a : J → κ) (v : J → ℝ) : MvPolynomial κ ℝ :=
  C (∏ i ∈ A \ H, v i) * ∏ i ∈ H, (MvPolynomial.X (a i) + C (v i))

private theorem eval_slotPolynomial {J κ : Type*} [DecidableEq J] (A H : Finset J)
    (a : J → κ) (v : J → ℝ) (z : κ → ℝ) :
    (slotPolynomial A H a v).eval z = mixedSlotProduct A H a v z := by
  simp [slotPolynomial, mixedSlotProduct]

theorem integrable_mixed_slots {J κ : Type*} [DecidableEq J] [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (A H : Finset J) (a : J → κ) (v : J → ℝ) :
    Integrable (mixedSlotProduct A H a v) (gaussianCoords 0 S) :=
  (WickStep.integrableEval S (slotPolynomial A H a v)).congr
    (Filter.Eventually.of_forall (eval_slotPolynomial A H a v))

theorem integrable_mixed_slot_covariance {J J' κ : Type*} [DecidableEq J] [DecidableEq J']
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (A H : Finset J) (B G : Finset J')
    (a : J → κ) (b : J' → κ) (v : J → ℝ) (w : J' → ℝ) :
    let μ := gaussianCoords 0 S
    let p := mixedSlotProduct A H a v
    let q := mixedSlotProduct B G b w
    Integrable (fun z => (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ)) μ := by
  intro μ p q
  let P := slotPolynomial A H a v - C (∫ x, p x ∂μ)
  let Q := slotPolynomial B G b w - C (∫ x, q x ∂μ)
  refine (WickStep.integrableEval S (P * Q)).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [eval_mul, P, Q, map_sub, eval_C, eval_slotPolynomial, p, q]

end

end SigmaModel.DriftMapRegularity
