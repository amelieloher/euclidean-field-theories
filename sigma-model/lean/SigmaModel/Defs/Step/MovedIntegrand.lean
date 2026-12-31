module

public import SigmaModel.Defs.Step.Contract

/-! The moved-term integrand (x.s67.smoothop, L1799–L1804, L1820–L1823). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

/-- The integrand of the unmarked single-term transfer. -/
noncomputable def StepOn.movedIntegrand (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
    (f : Config G n → 𝕜) (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) : 𝕜 :=
  let s : StepState n G G' := ⟨X.regionOf x Q, ∅, V,
    X.sample (X.regionOf x Q) ∅ V (fun y => X.parent V y) Z⟩
  ((X.att s (X.placeOf x Q) * X.graphMask s E : ℝ) : 𝕜) * f s.q

theorem StepOn.moved_eq_integral (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
    (f : Config G n → 𝕜) (S : Set (X.free (X.regionOf x Q) ∅ × Fin n → ℝ))
    (V : Config G' n) :
    X.moved x Q E f S V =
      ∫ Z in S, X.movedIntegrand x Q E f V Z ∂X.noise n (X.regionOf x Q) ∅ := rfl

end SigmaModel
