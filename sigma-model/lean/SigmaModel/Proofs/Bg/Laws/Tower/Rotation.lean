module

public import SigmaModel.Proofs.Bg.Laws.Tower.Density
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# CondLawRotation
Simultaneous orthogonal maps preserve bond energies and the reference law
(L5762, L5837, L5869, L6582).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Bg

open LawTower

private theorem continuous_rotConfig {ι : Type*} {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Continuous (rotConfig g : Config ι n → Config ι n) := by
  refine continuous_pi fun x => ?_
  refine Continuous.subtype_mk ?_ _
  exact g.continuous.comp (continuous_subtype_val.comp (continuous_apply x))

private theorem bondEnergy_rot {n t w : ℕ} (β : ℝ) (q : Config (Site t w) n)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (x : Site t w) (i : Fin 2) :
    bondEnergy β (rotConfig g q) x i = bondEnergy β q x i := by
  unfold bondEnergy
  have : ((rotConfig g q x : Sph n) : Amb n) - (rotConfig g q (x + step t w i) : Sph n) =
      g ((q x : Amb n) - q (x + step t w i)) := by
    rw [map_sub]; rfl
  rw [this, g.norm_map]

private theorem energyOn_rot {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w)) (q : Config (Site t w) n)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) : energyOn β Q (rotConfig g q) = energyOn β Q q := by
  unfold energyOn
  simp only [bondEnergy_rot]

private theorem glue_rot {n t w : ℕ} (Q : Finset (Site t w)) (q : Config Q n)
    (η : Config (Site t w) n) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    glue Q (rotConfig g q) (rotConfig g η) = rotConfig g (glue Q q η) := by
  funext x
  by_cases h : x ∈ Q <;> simp [glue, h, rotConfig]

private theorem measurable_dens {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) :
    Measurable fun q : Config Q n => ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η))) := by
  have : Continuous fun q : Config Q n => energyOn β Q (glue Q q η) :=
    (continuous_energyOn β Q).comp (continuous_glue Q η)
  exact (Real.continuous_exp.comp this.neg).measurable.ennreal_ofReal

theorem CondLawRotation.proof : CondLawRotation.Stmt := by
  intro n t w β Q η g
  have hp' : MeasurePreserving (rotConfig g : Config Q n → Config Q n)
      (productUnif Q n) (productUnif Q n) :=
    ProductRotation.proof (ι := Q) n (fun _ => g)
  have e1 : condLaw β Q (rotConfig g η) = (condLaw β Q η).map (rotConfig g) := by
    unfold condLaw
    rw [normalize_map _ hp'.measurable,
      ← map_withDensity_comp hp' (measurable_dens β Q (rotConfig g η))]
    congr 3
    funext q
    simp only [Function.comp, glue_rot, energyOn_rot]
  refine ⟨e1, ?_, ?_⟩
  · unfold condUpdate
    rw [e1, Measure.map_map (continuous_glue Q _).measurable hp'.measurable,
      Measure.map_map (continuous_rotConfig g).measurable (continuous_glue Q _).measurable]
    congr 1
    funext q
    simp only [Function.comp, glue_rot]
  · intro _ _
    have hm : Measurable (fun q : Config (Site t w) n =>
        ENNReal.ofReal (Real.exp (-torusEnergy β q))) := by
      have : Continuous fun q : Config (Site t w) n => torusEnergy β q := continuous_energyOn β _
      exact (Real.continuous_exp.comp this.neg).measurable.ennreal_ofReal
    unfold torusLaw
    rw [normalize_map _ (continuous_rotConfig g).measurable]
    have hp : MeasurePreserving (rotConfig g : Config (Site t w) n → Config (Site t w) n)
        (productUnif (Site t w) n) (productUnif (Site t w) n) :=
      ProductRotation.proof (ι := Site t w) n (fun _ => g)
    conv_rhs => rw [← map_withDensity_comp hp hm]
    congr 3
    funext q
    simp only [Function.comp, torusEnergy, energyOn_rot]

end SigmaModel.Bg

