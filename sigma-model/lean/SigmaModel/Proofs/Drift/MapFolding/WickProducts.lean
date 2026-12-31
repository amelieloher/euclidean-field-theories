module

public import SigmaModel.Proofs.Drift.MapFolding.MaskedMoment
public import SigmaModel.Proofs.Drift.MapFolding.MaskedCovariance
public import SigmaModel.Proofs.Drift.MapFolding.LeadingDiagrams

/-!
# Differentiated Gaussian corrections as edge products at L2435

Each differentiated at the outer slots slot has its one assigned direction.
The remaining fine slots contribute the covariance entries of one pairing.
A centered product uses only pairings with a joining edge.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg SigmaModel.Bg.WickPairings

namespace SigmaModel.DriftMapFold

open Classical in
private theorem mean_product_jet {J E : Type*} [DecidableEq J] {A : Finset J}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : J → E →L[ℝ] ℝ)
    {m : ℕ} (h : A.card = m) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => ∏ j ∈ A, L j v) 0 w =
      ∑ e : Fin m ↪ A, ∏ i, L (e i).val (w i) := by
  have he : (fun v => ∏ j ∈ A, L j v) = (fun v => ∏ j : A, L j.val v) := by
    funext v
    rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
  rw [he]
  apply monomial_jet_outer_product
  rw [Fintype.card_coe, h]

open Classical in
theorem masked_moment_edge_products {J κ E : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A N : Finset J) (hN : N ⊆ A)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) (m : ℕ) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v =>
      ∫ z, ∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + L j v) ∂gaussianCoords 0 S) 0 w =
      ∑ U ∈ N.powerset.filter (fun U => (A \ U).card = m),
        ∑ π : Finpartition U, if IsPairing π then
          ∑ e : Fin m ↪ ↥(A \ U),
            (∏ b : π.parts, S (a (pairingLeft π b)) (a (pairingRight π b))) *
              ∏ i, L (e i).val (w i)
        else 0 := by
  classical
  rw [differentiated_masked_moment S hS A N hN a L]
  refine sum_congr rfl fun U hU => ?_
  unfold meanSlotProduct
  rw [mean_product_jet L (mem_filter.mp hU).2]
  have hp : ∀ π : Finpartition U, (∏ b ∈ π.parts, blockWeight S a b) = pairingWeight S a π :=
    fun _ => rfl
  unfold sumWeights
  simp only [hp, sum_mul, sum_filter, pairingWeight_prod_edges]
  refine sum_congr rfl fun π _ => ?_
  by_cases hp : IsPairing π
  · rw [ite_eq_left hp, ite_eq_left hp, mul_sum]
  · rw [ite_eq_right hp, ite_eq_right hp, zero_mul]

open Classical in
theorem masked_covariance_edge_products {J κ E : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (A B N M : Finset J)
    (hA : N ⊆ A) (hB : M ⊆ B) (hAB : Disjoint A B)
    (a : J → κ) (L : J → E →L[ℝ] ℝ) (m : ℕ) (w : Fin m → E) :
    let μ := gaussianCoords 0 S
    let p (v : E) (z : κ → ℝ) := ∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + L j v)
    let q (v : E) (z : κ → ℝ) := ∏ j ∈ B, ((if j ∈ M then z (a j) else 0) + L j v)
    iteratedFDeriv ℝ m (fun v =>
        ∫ z, (p v z - ∫ x, p v x ∂μ) * (q v z - ∫ x, q v x ∂μ) ∂μ) 0 w =
      ∑ U ∈ N.powerset, ∑ V ∈ M.powerset.filter (fun V => ((A \ U) ∪ (B \ V)).card = m),
        ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
            (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V),
          ∑ e : Fin m ↪ ↥((A \ U) ∪ (B \ V)),
            (∏ b : π.parts, S (a (pairingLeft π b)) (a (pairingRight π b))) *
              ∏ i, L (e i).val (w i) := by
  classical
  intro μ p q
  rw [differentiated_masked_covariance S hS A B N M hA hB hAB a L m w]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V hv => ?_
  rw [mean_product_jet L (mem_filter.mp hv).2, sum_mul]
  refine sum_congr rfl fun π _ => ?_
  rw [pairingWeight_prod_edges, mul_sum]

end SigmaModel.DriftMapFold

