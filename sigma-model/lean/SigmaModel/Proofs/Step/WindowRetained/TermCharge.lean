module

public import SigmaModel.Proofs.Step.WindowRetained.ChargeSums
public import SigmaModel.Proofs.Step.WindowRetained.OriginGrouping

/-! A spatially summable numerical budget for each retained ordinary exponent,
LowWindowRetainedBound, L2028–L2060. -/

@[expose] public section

namespace SigmaModel.WindowRetained

open Classical ExpMatrixTerms ExpPolynomialTerms

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Local, matrix and old-polynomial charges, before the common scale losses. -/
noncomputable def termCharge (k : TermKind) (o : G') (P : Finset G') : ℝ :=
  match k with
  | .loc => if P = ∅ then 1 else 0
  | .mat j => walkCount X (2*(j.val+1)) o P + walkCount X (2*j.val+3) o P
  | .poly j => ∑ p ∈ polyOrders.filter (·.1 = j.val+1), grouped X p (o,P)
  | _ => 0

theorem termCharge_nonneg (k : TermKind) (o : G') (P : Finset G') :
    0 ≤ termCharge X k o P := by
  cases k with
  | loc => by_cases h : P = ∅ <;> simp [termCharge,h]
  | mat j => exact add_nonneg (walkCount_nonneg X _ _ _) (walkCount_nonneg X _ _ _)
  | poly j => exact Finset.sum_nonneg (fun p _ => grouped_nonneg X p (o,P))
  | _ => exact le_rfl

theorem fine_weight_abs (e : EdgeOf G) (o : G') :
    |endWeight X.g X.T X.T' e o| ≤ 1 := by
  unfold endWeight
  split_ifs <;> norm_num

theorem coarse_weight_abs (e : EdgeOf G') (o : G') :
    |coarseEndWeight X.T' e o| ≤ 1 := by
  unfold coarseEndWeight
  split_ifs <;> norm_num

theorem corner_weight_abs (y o : G') :
    |cornerWeight X.T' y o| ≤ 1 := by
  unfold cornerWeight
  split_ifs <;> norm_num

end SigmaModel.WindowRetained
