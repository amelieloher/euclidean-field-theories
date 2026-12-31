module

public import SigmaModel.Proofs.Exp.CoverChanges.Identity

/-!
# CoverChanges (L1697, L1743–L1750)

Combine the absolute majorant, grouped regularity, and the finite activation identity.
-/

public section

namespace SigmaModel

open CoverChangesProof

theorem CoverChanges.proof : CoverChanges.Stmt := by
  intro s hs
  obtain ⟨s₁, C, hs₁, hC, h⟩ := CoverChangesAbsolute.proof s hs
  refine ⟨s₁, C, hs₁, hC, ?_⟩
  intro 𝕜 _ n G I _ _ T u M K κ ε supp D d hu hM hK hk he hsupp hc hm hl hi ha hd hsite
  obtain ⟨N, hn, hb, hsite', habs⟩ :=
    h 𝕜 n G I T u M K κ ε supp D d hu hM hK hk he hsupp hc hm hl hi ha hd hsite
  refine ⟨regular_of_absolute hs hK hsupp hc hm hl hi N hn hb hsite' habs, ?_⟩
  intro _ _ V
  exact finite_identity hK supp D ha V

end SigmaModel
