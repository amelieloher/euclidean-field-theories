module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation

/-! Translation of arbitrary microscopic corners, L5152–L5156.
Adapted from the private proof in Excess/Replacement/CountOneSide.lean
in this SigmaModel repository. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory
open scoped ENNReal

private theorem torusEnergy_translate {t w n : ℕ} [NeZero t] [NeZero w]
    (β : ℝ) (c : Site t w) (q : Config (Site t w) n) :
    torusEnergy β (q ∘ Equiv.addLeft c) = torusEnergy β q := by
  simp only [torusEnergy, energyOn, bondsMeeting_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft c) (fun x => bondEnergy β q x i)]
  simp only [bondEnergy, Function.comp_apply, Equiv.coe_addLeft, add_assoc]

theorem torusLaw_translate {t w n : ℕ} [NeZero t] [NeZero w] (hn : 0 < n)
    (β : ℝ) (c : Site t w) :
    MeasurePreserving (fun q : Config (Site t w) n => q ∘ Equiv.addLeft c)
      (torusLaw β t w n) (torusLaw β t w n) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let e : Equiv.Perm (Site t w) := Equiv.addLeft c
  let E := MeasurableEquiv.piCongrLeft (fun _ : Site t w => Sph n) e.symm
  let T (q : Config (Site t w) n) := q ∘ e
  let d (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  have hE : (E : Config (Site t w) n → Config (Site t w) n) = T := by
    funext q x
    change Equiv.piCongrLeft (fun _ : Site t w => Sph n) e.symm q x = q (e x)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : Site t w => Sph n) e.symm q (e x)
  have hT : MeasurePreserving T (productUnif (Site t w) n) (productUnif (Site t w) n) := by
    rw [← hE]
    exact measurePreserving_piCongrLeft (fun _ : Site t w => sphUnif n) e.symm
  have hd : Measurable d :=
    (continuous_energyOn β (Finset.univ : Finset (Site t w))).neg.rexp.measurable.ennreal_ofReal
  have hcomp : d ∘ T = d := funext fun q => by
    simp only [Function.comp_apply, d, T, e, torusEnergy_translate]
  have hmap := Bg.LawTower.map_withDensity_comp hT hd
  rw [hcomp] at hmap
  refine ⟨hT.measurable, ?_⟩
  change (normalize ((productUnif (Site t w) n).withDensity d)).map T = normalize _
  rw [Bg.LawTower.normalize_map _ hT.measurable, hmap]

end SigmaModel.MobRadialBounds
