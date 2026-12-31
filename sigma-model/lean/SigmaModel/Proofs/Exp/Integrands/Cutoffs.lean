module

public import SigmaModel.Proofs.Exp.Integrands.Assigned
public import SigmaModel.Proofs.Exp.Integrands.CutoffBase

/-!
# Compulsory factors and cutoffs for IntegrandBounded (L1435–L1444, L1467–L1469)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

theorem bm_marked (hK : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1 / 4)
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    BoundedMeasurable (fun q => X.marked ⟨B, m, V, q⟩ act A) := by
  classical
  have hf : BoundedMeasurable (fun q =>
      -X.b * X.assigned ⟨B, m, V, q⟩ A -
        (∑ x ∈ X.fixed B m, X.nuFree n (X.T.lift x)) +
        ∑ x ∈ X.free B m, X.within m 4 (X.T.sitePlace x)
          (X.nu B m x - X.nuFree n (X.T.lift x))) :=
    (((const (-X.b)).mul (bm_assigned X B m V A)).sub (const _)).add (const _)
  let S := (X.free B m).filter fun x => X.Near m 14 (X.T.sitePlace x)
  let R := (X.free B m).filter fun x => X.Near m 20 (X.T.sitePlace x)
  have hj := BoundedMeasurable.finsetProd S fun x _ => bm_jacobian X V hK hsmall x
  have ha := BoundedMeasurable.finsetProd R fun x _ => bounded_cutB X V x
  exact ((((const ((gaussVol n X.b)⁻¹ ^ (X.fixed B m).card)).mul
    (hf.comp_continuous Real.continuous_exp)).mul
    (bm_markTests X B m V act A)).mul hj).mul ha

end SigmaModel.IntegrandBounded
