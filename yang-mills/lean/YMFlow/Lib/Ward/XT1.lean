module

public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward10

/-!
# YMFlow.Lib.Ward.XT1

Library subject `Ward`: two declarations held by two M3 proofs, copied here from one of them unchanged except for
their namespace. Sources:

- `YMFlow.M3.Proofs.Generator.Rng` (`c2_of_mag`, `C2.swap`: the canonical copies)
- `YMFlow.M3.Proofs.Reduction.Cx` (`line_C2`) and `YMFlow.M3.Proofs.Reduction.Ln` (`C2.tp`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ} {S S' : Type}

/-- A kernel which commutes with the magnetic translations is covariant label by label. -/
theorem c2_of_mag {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (hF : F.CommMagnetic X dS dS') :
    C2 X dS dS' (tl F.lab) := fun u s s' r r' => by
  have h := mag_blk X hF (u := u) trivial s s'
  have e : blk (tl F.lab) (dS.shift u s) (dS'.shift u s') =
      (eM X u (dS.pos s)).transpose * blk (tl F.lab) s s' * eM X u (dS'.pos s') := by
    rw [h]
    simp only [← Matrix.mul_assoc]
    rw [eM_transpose_mul, Matrix.one_mul, Matrix.mul_assoc, eM_transpose_mul, Matrix.mul_one]
  refine (congrFun (congrFun e r) r').trans ?_
  unfold tw
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, Matrix.transpose_apply]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => mul_comm _ _)

/-- The transpose of a covariant kernel is covariant. -/
theorem C2.swap {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {f : S × LieIdx N → S' × LieIdx N → T3}
    (h : C2 X dS dS' f) : C2 X dS' dS (tp f) := fun u s s' r r' => by
  show f _ _ = _
  rw [h, tw_comm]; rfl

end YMFlow.Lib.Ward
