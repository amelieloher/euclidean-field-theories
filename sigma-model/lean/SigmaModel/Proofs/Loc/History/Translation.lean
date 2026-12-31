module

public import SigmaModel.Statements.Loc.History

/-! Microscopic translation invariance for the translated grids of L2721. -/

public section

open MeasureTheory

namespace SigmaModel

theorem LocMicroscopicTranslation.proof : LocMicroscopicTranslation.Stmt := by
  intro n _ G _ _ T β a
  let e : G ≃ G := Equiv.addRight a
  let E := MeasurableEquiv.piCongrLeft (fun _ : G => Sph n) e.symm
  have hEapply (q : Config G n) (x : G) : E q x = q (x + a) := by
    change (MeasurableEquiv.piCongrLeft (fun _ : G => Sph n) e.symm) q x = q (e x)
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ => Sph n) e.symm q (e x)
  have hE : MeasurePreserving E (productUnif G n) (productUnif G n) := by
    let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
    exact measurePreserving_piCongrLeft (fun _ : G => sphUnif n) e.symm
  have henergy (q : Config G n) : periodEnergy T.proj β (E q) = periodEnergy T.proj β q := by
    unfold periodEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hEapply]
    simp only [add_right_comm _ (T.proj (Bg.latticeStep i)) a]
    exact e.sum_comp (fun x => β / 2 * ‖(q x : Amb n) - q (x + T.proj (Bg.latticeStep i))‖ ^ 2)
  let d (q : Config G n) := ENNReal.ofReal (Real.exp (-periodEnergy T.proj β q))
  have hd : Measurable d := by unfold d periodEnergy; fun_prop
  let ν := (productUnif G n).withDensity d
  have hν : ν.map E = ν := by
    ext s hs
    rw [Measure.map_apply E.measurable hs, withDensity_apply _ (E.measurable hs),
      withDensity_apply _ hs, ← lintegral_indicator (E.measurable hs), ← lintegral_indicator hs,
      ← hE.lintegral_comp (hd.indicator hs)]
    refine lintegral_congr fun q => ?_
    by_cases hq : E q ∈ s <;> simp [Set.indicator, hq, d, henergy]
  have heq : (fun (q : Config G n) x => q (x + a)) = E :=
    funext fun q => funext fun x => (hEapply q x).symm
  rw [heq]
  change (normalize ν).map E = normalize ν
  rw [normalize, Measure.map_smul _ E.measurable.aemeasurable, hν]

end SigmaModel
