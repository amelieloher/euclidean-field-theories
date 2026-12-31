module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity

/-!
# Exchange of the torus periods

Proves `TorusLawSwap` by reindexing the product law and both bond sums
(L203–L207, L2779).
-/

public section

open MeasureTheory

namespace SigmaModel.Bg

theorem TorusLawSwap.proof : TorusLawSwap.Stmt := by
  intro t w n _ _ β hn
  let _ : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site w t => Sph n)
    (Equiv.prodComm (ZMod t) (ZMod w))
  have hEf : (E : Config (Site t w) n → Config (Site w t) n) = fun q x => q (x.2, x.1) := by
    funext q x
    have := Equiv.piCongrLeft_apply_apply (fun _ : Site w t => Sph n)
      (Equiv.prodComm (ZMod t) (ZMod w)) q (x.2, x.1)
    exact this
  have hE : MeasurePreserving E (productUnif (Site t w) n)
      (productUnif (Site w t) n) :=
    measurePreserving_piCongrLeft (fun _ : Site w t => sphUnif n) _
  have hen : ∀ q : Config (Site t w) n, torusEnergy β (E q) = torusEnergy β q := by
    intro q
    rw [hEf]
    simp only [torusEnergy, energyOn, bondsMeeting_univ, Fin.sum_univ_two]
    rw [add_comm]
    congr 1
    · exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a, b⟩ => by
        simp [bondEnergy, step]
    · exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a, b⟩ => by
        simp [bondEnergy, step]
  let d (q : Config (Site w t) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hd : Measurable d := by
    unfold d torusEnergy energyOn bondEnergy
    fun_prop
  have hv : Measure.map E ((productUnif (Site t w) n).withDensity fun q =>
      ENNReal.ofReal (Real.exp (-torusEnergy β q))) = (productUnif (Site w t) n).withDensity d := by
    ext s hs
    rw [Measure.map_apply E.measurable hs, withDensity_apply _ (E.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (E.measurable hs),
      ← lintegral_indicator hs, ← hE.lintegral_comp (hd.indicator hs)]
    refine lintegral_congr fun q => ?_
    by_cases h : E q ∈ s <;> simp [Set.indicator, h, d, hen]
  rw [← hEf]
  refine ⟨E.measurable, ?_⟩
  unfold torusLaw normalize
  rw [Measure.map_smul _ E.measurable.aemeasurable, hv]
  congr 2
  rw [← hv, Measure.map_apply E.measurable MeasurableSet.univ, Set.preimage_univ]

end SigmaModel.Bg
