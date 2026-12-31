module

public import Phi44.Defs.S8b.Flow
public import Phi44.Defs.S8a.Coords

/-! Reading a quartic tensor on the side used in the next step. -/

namespace Phi44.Proofs

variable {N N' : ℕ} [NeZero N] [NeZero N']

/-- Transport the four indices of a tensor along equality of torus sides. -/
@[expose] public def qdiffCast (e : N = N') (F : (Fin 4 → TorusSite N) → ℝ)
    (xs : Fin 4 → TorusSite N') : ℝ :=
  F (fun j => (siteCast e).symm (xs j))

public theorem qdiff_cast_norm (e : N = N') (ρ : ℝ) (F : (Fin 4 → TorusSite N) → ℝ) :
    norm4 ρ (qdiffCast e F) = norm4 ρ F := by
  subst N'
  rfl

public theorem qdiff_cast_properties (e : N = N') {F : (Fin 4 → TorusSite N) → ℝ}
    (hF : TensorTranslationInvariant F ∧ tensorTotal F = 0) :
    TensorTranslationInvariant (qdiffCast e F) ∧ tensorTotal (qdiffCast e F) = 0 := by
  subst N'
  exact hF

public theorem qdiff_cast_coordF4 {b : ℕ} [NeZero b] (e : N = N')
    (i : ℕ) (H : TorusField N → ℝ) (ν t g : ℝ) :
    coordF4 b i N' t (transportEnergy e H) ν g =
      qdiffCast e (coordF4 b i N t H ν g) := by
  subst N'
  rfl

end Phi44.Proofs
