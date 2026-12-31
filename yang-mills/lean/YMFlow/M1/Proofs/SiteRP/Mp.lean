module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Measure-preserving reindexing with inversions (helper of SiteRP)

`pullAbs τ sg U e = (U (τ e))^{±1}`: the map of fields `U ↦ U^Θ` of Definition 2.7, with the involution
`τ` of the links and the orientation `sg`. If the law of one coordinate is invariant under inversion, it
preserves the product measure.
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open MeasureTheory

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- `g` if `b`, else `g⁻¹`. -/
def sgn (b : Bool) (g : G) : G := if b then g else g⁻¹

/-- `(U^Θ)(e) = U(τ e)^{±1}`. -/
def pullAbs {E : Type} (τ : E → E) (sg : E → Bool) (U : E → G) : E → G :=
  fun e => sgn (sg e) (U (τ e))

omit [MeasurableSpace G] [MeasurableInv G] in
theorem pullAbs_apply {E : Type} (τ : E → E) (sg : E → Bool) (U : E → G) (e : E) :
    pullAbs τ sg U e = sgn (sg e) (U (τ e)) := rfl

theorem measurePreserving_sgn (ν : Measure G) (hν : ν.map (·⁻¹) = ν) (b : Bool) :
    MeasurePreserving (sgn b : G → G) ν ν := by
  cases b
  · exact ⟨measurable_inv, hν⟩
  · exact MeasurePreserving.id ν

theorem measurePreserving_reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] (ν : Measure G)
    [SigmaFinite ν] (hν : ν.map (·⁻¹) = ν) (σ : ι' ≃ ι) (s : ι' → Bool) :
    MeasurePreserving (fun (U : ι → G) (i' : ι') => sgn (s i') (U (σ i')))
      (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι' => ν) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι' => G) σ.symm)
      (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι' => ν) :=
    measurePreserving_piCongrLeft (α := fun _ : ι' => G) (fun _ => ν) σ.symm
  have h2 : MeasurePreserving (fun (a : ι' → G) (i' : ι') => sgn (s i') (a i'))
      (Measure.pi fun _ : ι' => ν) (Measure.pi fun _ : ι' => ν) :=
    measurePreserving_pi (fun _ : ι' => ν) (fun _ : ι' => ν)
      (f := fun i' => (sgn (s i') : G → G)) fun i' => measurePreserving_sgn ν hν (s i')
  convert h2.comp h1 using 1
  funext U i'
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem measurePreserving_pullAbs {E : Type} [Fintype E] (ν : Measure G) [SigmaFinite ν]
    (hν : ν.map (·⁻¹) = ν) (τ : E → E) (hτ : ∀ e, τ (τ e) = e) (sg : E → Bool) :
    MeasurePreserving (pullAbs τ sg : (E → G) → E → G) (Measure.pi fun _ : E => ν)
      (Measure.pi fun _ : E => ν) :=
  measurePreserving_reindex ν hν (Function.Involutive.toPerm τ hτ) sg

end YMFlow.M1.SiteRP
