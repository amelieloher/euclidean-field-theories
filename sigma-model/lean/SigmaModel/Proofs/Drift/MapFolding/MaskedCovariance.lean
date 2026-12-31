module

public import SigmaModel.Proofs.Drift.MapFolding.ShiftedCovariance
public import SigmaModel.Proofs.Drift.MapFolding.MonomialJet

/-!
# Connected action terms with deterministic coarse slots

L2255 and L2435. The deterministic slot products factor through centering.
The two fine subsets are paired before the outer directions are assigned.
-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapFold

open Bg Bg.WickPairings

private theorem masked_prod {J κ : Type*} [DecidableEq J]
    (A N : Finset J) (hN : N ⊆ A) (a : J → κ) (u : J → ℝ) (z : κ → ℝ) :
    (∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + u j)) =
      (∏ j ∈ A \ N, u j) * ∏ j ∈ N, (z (a j) + u j) := by
  have hd : Disjoint (A \ N) N := disjoint_sdiff_self_left
  conv_lhs => rw [← sdiff_union_of_subset hN, prod_union hd]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [(mem_sdiff.mp hj).2]
  · exact prod_congr rfl fun j hj => by simp [hj]

open Classical in
/-- The covariance with masked Gaussian slots is still a joined Wick sum. -/
theorem masked_coord_covariance {J κ : Type*} [LinearOrder J]
    [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A B N M : Finset J) (hA : N ⊆ A) (hB : M ⊆ B) (hAB : Disjoint A B)
    (a : J → κ) (u : J → ℝ) :
    let μ := gaussianCoords 0 S
    let p (z : κ → ℝ) := ∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + u j)
    let q (z : κ → ℝ) := ∏ j ∈ B, ((if j ∈ M then z (a j) else 0) + u j)
    (∫ z, (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ) ∂μ) =
      ∑ U ∈ N.powerset, ∑ V ∈ M.powerset,
        (∏ j ∈ (A \ U) ∪ (B \ V), u j) *
        ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
          (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight S a π := by
  classical
  intro μ p q
  let c := ∏ j ∈ A \ N, u j
  let d := ∏ j ∈ B \ M, u j
  let p₀ (z : κ → ℝ) := ∏ j ∈ N, (z (a j) + u j)
  let q₀ (z : κ → ℝ) := ∏ j ∈ M, (z (a j) + u j)
  have hp : p = fun z => c * p₀ z := funext (masked_prod A N hA a u)
  have hq : q = fun z => d * q₀ z := funext (masked_prod B M hB a u)
  rw [hp, hq]
  simp only [integral_const_mul, ← mul_sub]
  have he (z : κ → ℝ) :
      (c * (p₀ z - ∫ x, p₀ x ∂μ)) * (d * (q₀ z - ∫ x, q₀ x ∂μ)) =
        (c * d) * ((p₀ z - ∫ x, p₀ x ∂μ) * (q₀ z - ∫ x, q₀ x ∂μ)) := by ring
  simp_rw [he]
  rw [integral_const_mul, shifted_coord_covariance S hS N M (hAB.mono hA hB) a u, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [mul_sum]
  refine sum_congr rfl fun V hV => ?_
  have h₁ : (∏ j ∈ A \ U, u j) = (∏ j ∈ A \ N, u j) * ∏ j ∈ N \ U, u j := by
    rw [← sdiff_union_sdiff_cancel hA (mem_powerset.mp hU),
      prod_union (disjoint_sdiff_self_left.mono_right sdiff_subset)]
  have h₂ : (∏ j ∈ B \ V, u j) = (∏ j ∈ B \ M, u j) * ∏ j ∈ M \ V, u j := by
    rw [← sdiff_union_sdiff_cancel hB (mem_powerset.mp hV),
      prod_union (disjoint_sdiff_self_left.mono_right sdiff_subset)]
  rw [prod_union (hAB.mono sdiff_subset sdiff_subset), h₁, h₂,
    prod_union (hAB.mono (sdiff_subset.trans hA) (sdiff_subset.trans hB))]
  unfold c d
  ring

open Bg Bg.WickPairings

open Classical in
/-- Keep exactly the subsets whose unused slots can take all the derivatives. -/
theorem differentiated_masked_covariance {J κ E : Type*} [LinearOrder J]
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
        (∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
            (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight S a π) *
          iteratedFDeriv ℝ m (fun v => ∏ j ∈ (A \ U) ∪ (B \ V), L j v) 0 w := by
  classical
  intro μ p q
  let F (U V : Finset J) := (A \ U) ∪ (B \ V)
  let R (U V : Finset J) (v : E) := ∏ j ∈ F U V, L j v
  let W (U V : Finset J) :=
    ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
        (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight S a π
  have he (v : E) :
      (∫ z, (p v z - ∫ x, p v x ∂μ) * (q v z - ∫ x, q v x ∂μ) ∂μ) =
        ∑ U ∈ N.powerset, ∑ V ∈ M.powerset, W U V * R U V v := by
    rw [masked_coord_covariance S hS A B N M hA hB hAB a (fun j => L j v)]
    exact sum_congr rfl fun U _ => sum_congr rfl fun V _ => mul_comm _ _
  have hM (U V : Finset J) : ContDiffAt ℝ m (R U V) 0 :=
    contDiffAt_prod fun j _ => (L j).contDiff.contDiffAt
  have hW (U V : Finset J) : ContDiffAt ℝ m (fun v => W U V * R U V v) 0 :=
    (contDiffAt_const (c := W U V)).mul (hM U V)
  rw [funext he, iteratedFDeriv_fun_sum_apply
    (fun U _ => ContDiffAt.sum fun V _ => hW U V), _root_.sum_apply]
  refine sum_congr rfl fun U _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun V _ => hW U V), _root_.sum_apply, sum_filter]
  refine sum_congr rfl fun V _ => ?_
  rw [show (fun v => W U V * R U V v) = (fun v => W U V • R U V v) from rfl,
    iteratedFDeriv_const_smul_apply' (a := W U V) (hM U V)]
  change W U V * iteratedFDeriv ℝ m (R U V) 0 w =
    if (F U V).card = m then W U V * iteratedFDeriv ℝ m (R U V) 0 w else 0
  by_cases h : (F U V).card = m
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  have hfunc : R U V = (fun v => ∏ j : F U V, L j v) := by
    funext v
    unfold R
    rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
  have hm : m ≠ Fintype.card (F U V) := by simpa only [Fintype.card_coe] using Ne.symm h
  rw [hfunc, monomial_jet_eq_zero_of_ne_card _ _ hm, mul_zero]

end SigmaModel.DriftMapFold

