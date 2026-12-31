module

public import SigmaModel.Proofs.Drift.MapFolding.GaussianSlots
public import SigmaModel.Proofs.Drift.MapFolding.MonomialJet

/-!
# Fine and coarse slots in a single action term

L2255 and L2435. Slots in the observation vertex can be deterministic.
Only the fine slots may be used in a Gaussian pair.
-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapFold

open Bg Bg.WickPairings

/-- The polynomial of mean slots left after the Gaussian labels are specified. -/
@[expose] noncomputable def meanSlotProduct {J E : Type*} [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A U : Finset J) (L : J → E →L[ℝ] ℝ) (v : E) : ℝ :=
  ∏ j ∈ A \ U, L j v

open Classical in
theorem masked_moment {J κ E : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A N : Finset J) (hN : N ⊆ A)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) (v : E) :
    (∫ z, ∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + L j v) ∂gaussianCoords 0 S) =
      ∑ U ∈ N.powerset, sumWeights (blockWeight S a) U * meanSlotProduct A U L v := by
  classical
  have hd : Disjoint (A \ N) N := disjoint_sdiff_self_left
  have hprod (z : κ → ℝ) :
      (∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + L j v)) =
        (∏ j ∈ A \ N, L j v) * ∏ j ∈ N, (z (a j) + L j v) := by
    conv_lhs => rw [← sdiff_union_of_subset hN, prod_union hd]
    congr 1
    · exact prod_congr rfl fun j hj => by simp [(mem_sdiff.mp hj).2]
    · exact prod_congr rfl fun j hj => by simp [hj]
  simp_rw [hprod]
  rw [integral_const_mul, shifted_coord_moment S hS, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  have hU' := mem_powerset.mp hU
  have he : (A \ N) ∪ (N \ U) = A \ U := sdiff_union_sdiff_cancel hN hU'
  rw [meanSlotProduct, ← he, prod_union (hd.mono_right sdiff_subset)]
  ring

open Classical in
theorem differentiated_masked_moment {J κ E : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A N : Finset J) (hN : N ⊆ A)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) (m : ℕ) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v =>
      ∫ z, ∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + L j v) ∂gaussianCoords 0 S) 0 w =
      ∑ U ∈ N.powerset.filter (fun U => (A \ U).card = m),
        sumWeights (blockWeight S a) U *
          iteratedFDeriv ℝ m (meanSlotProduct A U L) 0 w := by
  classical
  let W (U : Finset J) := sumWeights (blockWeight S a) U
  have hcd (U : Finset J) : ContDiffAt ℝ m (meanSlotProduct A U L) 0 :=
    contDiffAt_prod fun j _ => (L j).contDiff.contDiffAt
  simp_rw [masked_moment S hS A N hN a L]
  rw [iteratedFDeriv_fun_sum_apply
    (fun U _ => (contDiffAt_const (c := W U)).mul (hcd U)), _root_.sum_apply, sum_filter]
  refine sum_congr rfl fun U _ => ?_
  change iteratedFDeriv ℝ m (fun v => W U • meanSlotProduct A U L v) 0 w = _
  rw [iteratedFDeriv_const_smul_apply' (a := W U) (hcd U)]
  by_cases h : (A \ U).card = m
  · rw [ite_eq_left h]
    rfl
  rw [ite_eq_right h]
  have he : meanSlotProduct A U L = (fun v => ∏ j : ↥(A \ U), L j v) := by
    funext v
    rw [meanSlotProduct, Finset.prod_subtype _ (fun _ => Iff.rfl)]
  have hc : m ≠ Fintype.card ↥(A \ U) := by simpa only [Fintype.card_coe] using Ne.symm h
  rw [he, smul_apply, monomial_jet_eq_zero_of_ne_card
    (fun j : ↥(A \ U) => L j.val) _ hc, smul_zero]

end SigmaModel.DriftMapFold
