module

public import Phi44.Defs.S12.Chain
import Mathlib.Tactic.Ring

/-!
# Unrolling the weighted transfer

The commutator identity through one observation link is Step 6,
paper lines 4273–4274.
-/

open Filter MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.Average

/-- Move a deterministic weight across one conditional link. Both
integrals on the right are true integrals under the supplied bounds. -/
public theorem weighted_link_step (C : ObservationChain) (J : C.LinkFamily)
    (e : ℕ) (he : e ≤ C.M) {U : Type}
    (a : TorusField (C.extSide e) → U → TorusSite (C.extSide e) → ℂ)
    (w : U → TorusSite (C.extSide e) → ℂ)
    (v : U → TorusSite (C.extSide (e + 1)) → ℂ)
    (s : TorusField (C.extSide (e + 1))) (x : U) (y : TorusSite (C.extSide (e + 1)))
    (hw : Integrable (fun z => ∑ u, (J e s z u y : ℂ) * (w x u * a z x u)) (C.stepLaw e he s))
    (hE : Integrable
      (fun z => ∑ u, (v x y - w x u) * (J e s z u y : ℂ) * a z x u) (C.stepLaw e he s)) :
    v x y * C.linkStepExt J e he a s x y =
      C.linkStepExt J e he (fun z x u => w x u * a z x u) s x y +
        ∫ z, ∑ u, (v x y - w x u) * (J e s z u y : ℂ) * a z x u ∂C.stepLaw e he s := by
  unfold ObservationChain.linkStepExt
  rw [← integral_const_mul, ← integral_add hw hE]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

end Phi44.Proofs.Average
