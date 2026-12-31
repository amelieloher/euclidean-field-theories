module

public import Phi44.Defs.S7.FirstEnergy
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Translation invariance of the Gibbs measure on the torus

The Gibbs measure of the torus of side `L` is invariant under the translations of the torus: the energy is, and Lebesgue measure
on `ℝ^(L⁴)` is. Hence the law of `φ(x)` does not depend on `x`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.DynExist

variable (L : ℕ) [NeZero L]

/-- The translation `φ ↦ φ(· + a)` of fields on the torus. -/
noncomputable def torusShift (a : TorusSite L) : TorusField L ≃ᵐ TorusField L :=
  MeasurableEquiv.arrowCongr' (Equiv.subRight a) (MeasurableEquiv.refl ℝ)

omit [NeZero L] in
theorem torusShift_apply (a : TorusSite L) (φ : TorusField L) (x : TorusSite L) :
    torusShift L a φ x = φ (x + a) := by
  simp [torusShift, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

theorem measurePreserving_torusShift (a : TorusSite L) :
    MeasurePreserving (torusShift L a) (volume : Measure (TorusField L)) volume :=
  volume_preserving_arrowCongr' (Equiv.subRight a) (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)

theorem gibbsEnergy_torusShift (mass g : ℝ) (a : TorusSite L) (φ : TorusField L) :
    gibbsEnergy L mass g (torusShift L a φ) = gibbsEnergy L mass g φ := by
  unfold gibbsEnergy
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  have : ∀ k, torusGrad L (torusShift L a φ) x k = torusGrad L φ (x + a) k := fun k => by
    simp only [torusGrad, torusShift_apply]
    rw [add_right_comm]
  simp only [this, torusShift_apply, Equiv.coe_addRight]

theorem measurable_gibbsEnergy (mass g : ℝ) : Measurable (gibbsEnergy L mass g) := by
  unfold gibbsEnergy torusGrad
  fun_prop

theorem lintegral_torusGibbs_shift (mass g : ℝ) (a : TorusSite L) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ φ, h (φ a) ∂torusGibbs L mass g = ∫⁻ φ, h (φ 0) ∂torusGibbs L mass g := by
  unfold torusGibbs
  rw [lintegral_tilted, lintegral_tilted]
  set w : TorusField L → ℝ≥0∞ := fun φ =>
    ENNReal.ofReal (Real.exp (-gibbsEnergy L mass g φ) / ∫ x, Real.exp (-gibbsEnergy L mass g x)) with hw
  have hmeas : Measurable fun ψ : TorusField L => w ψ * h (ψ 0) :=
    (ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_gibbsEnergy L mass g).neg).div_const _)).mul
      (hh.comp (measurable_pi_apply 0))
  have := (measurePreserving_torusShift L a).lintegral_comp hmeas
  simp only [hw, torusShift_apply, gibbsEnergy_torusShift, zero_add] at this
  exact this

end Phi44.Proofs.DynExist
