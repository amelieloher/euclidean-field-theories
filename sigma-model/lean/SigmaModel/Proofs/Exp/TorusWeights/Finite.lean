module

public import Mathlib.Data.Finset.Image

/-! Finite-coordinate equivalences for the common lift in TorusSelectionIntegral (L2112). -/

public section

namespace SigmaModel

open Classical in
/-- An injection on a finite set gives an equivalence with its image under any chosen
description of the image. -/
@[expose] noncomputable def finsetImageEquiv {I J : Type} (S : Finset I) (T : Finset J)
    (f : I → J) (him : S.image f = T) (hi : Set.InjOn f (S : Set I)) : S ≃ T :=
  Equiv.ofBijective (fun x : S => ⟨f x, him ▸ Finset.mem_image_of_mem _ x.property⟩)
    ⟨fun x y h => Subtype.ext (hi x.property y.property (congrArg Subtype.val h)),
      fun y => by
        have hy : y.val ∈ S.image f := him.symm ▸ y.property
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hy
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

end SigmaModel
