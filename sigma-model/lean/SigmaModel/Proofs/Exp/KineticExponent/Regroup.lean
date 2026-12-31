module

public import SigmaModel.Statements.Exp.Product

/-!
# Regrouping absolutely summable exponent series (L1463–L1467)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

theorem sum_tsum_by_key {ι J E : Type*} [Fintype J] [NormedAddCommGroup E]
    [CompleteSpace E] (f : ι → E) (key : ι → J) (hf : Summable f) :
    (∑ j : J, ∑' i, if key i = j then f i else 0) = ∑' i, f i := by
  have hs (j : J) : Summable (fun i => if key i = j then f i else 0) := by
    exact hf.indicator {i | key i = j}
  rw [← Summable.tsum_finsetSum (fun j _ => hs j)]
  apply tsum_congr
  intro i
  rw [Finset.sum_ite_eq]
  simp

theorem sum_fold_smul {ι J E : Type*} [Fintype J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ι → ℝ) (key : ι → J) (v : J → E)
    (hf : Summable (fun i => ‖f i‖)) (hv : Summable (fun i => f i • v (key i))) :
    (∑ j : J, (∑' i : {i // key i = j}, f i.val) • v j) =
      ∑' i, f i • v (key i) := by
  let e := Equiv.sigmaFiberEquiv key
  rw [← e.tsum_eq _]
  change _ = ∑' c, ((fun i => f i • v (key i)) ∘ e) c
  rw [(hv.comp_injective e.injective).tsum_sigma, tsum_fintype]
  apply sum_congr rfl
  intro j _
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (v j)
  have h := hf.of_norm.subtype (fun i => key i = j)
  calc
    _ = L (∑' i : {i // key i = j}, f i.val) := rfl
    _ = ∑' i : {i // key i = j}, L (f i.val) := L.map_tsum h
    _ = _ := by
      apply tsum_congr
      intro i
      change f i.val • v j = f i.val • v (key i.val)
      rw [i.property]

end SigmaModel.KineticExponentIdentity
