module

public import Phi44.Proofs.S1011.Cov.SpinLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Normalized Lebesgue measure on the Brillouin zone and Haar measure on the
momentum torus, as used in lines 3083–3085. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Set
open scoped ENNReal

private def halfCube : Set (Fin 4 → ℝ) :=
  Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)

private theorem halfCube_rescale_preimage :
    (fun p : Fin 4 → ℝ => (2 * Real.pi)⁻¹ • p) ⁻¹' halfCube = brillouinZone := by
  ext p
  have hp := Real.pi_pos
  change ((∀ i, -(1 / 2 : ℝ) ≤ (2 * Real.pi)⁻¹ * p i) ∧
      (∀ i, (2 * Real.pi)⁻¹ * p i ≤ 1 / 2)) ↔
      ((∀ i, -Real.pi ≤ p i) ∧ (∀ i, p i ≤ Real.pi))
  simp_rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * Real.pi),
    div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
  have he : -(1 / 2 : ℝ) * (2 * Real.pi) = -Real.pi := by ring
  have he' : (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
  rw [he, he']

private theorem subCube_map :
    (volume.restrict brillouinZone : Measure (Fin 4 → ℝ)).map
      (fun p => (2 * Real.pi)⁻¹ • p) =
      ENNReal.ofReal ((2 * Real.pi) ^ 4) • volume.restrict halfCube := by
  let a := (2 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hm : Measurable (fun p : Fin 4 → ℝ => a • p) := measurable_const_smul a
  ext S hS
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), Measure.smul_apply,
    Measure.restrict_apply hS, smul_eq_mul, ← halfCube_rescale_preimage, ← preimage_inter]
  have h := Measure.addHaar_preimage_smul (volume : Measure (Fin 4 → ℝ)) ha.ne' (S ∩ halfCube)
  simpa only [a, Module.finrank_fin_fun, inv_pow, inv_inv,
    abs_of_pos (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) 4)] using h

private theorem unitCube_map :
    (volume.restrict halfCube : Measure (Fin 4 → ℝ)).map
      (fun p => fun i => (p i : UnitAddCircle)) = (volume : Measure (UnitAddTorus (Fin 4))) := by
  let c : Fin 4 → ℝ := fun _ => -(1 / 2 : ℝ)
  let d : Fin 4 → ℝ := fun _ => 1 / 2
  have hcd (i : Fin 4) : c i + 1 = d i := by norm_num [c, d]
  have hbox : volume.restrict halfCube = Measure.pi (fun i => (volume : Measure ℝ).restrict
      (Ioc (c i) (c i + 1))) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    apply Measure.restrict_congr_set
    simp_rw [hcd]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (f := c) (g := d) (μ := fun _ => volume)).symm
  rw [hbox]
  exact (measurePreserving_pi _ _ (fun i => AddCircle.measurePreserving_mk 1 (c i))).map_eq

/-- The angular quotient sends normalized Lebesgue measure on the Brillouin zone
to the unit torus Haar measure. -/
public theorem covariance_brillouin_quotient_map :
    (volume.restrict brillouinZone).map covariance_momentumQuotient =
      ENNReal.ofReal ((2 * Real.pi) ^ 4) • (volume : Measure (UnitAddTorus (Fin 4))) := by
  let f (p : Fin 4 → ℝ) := (2 * Real.pi)⁻¹ • p
  let h (p : Fin 4 → ℝ) : UnitAddTorus (Fin 4) := fun i => p i
  have hf : Measurable f := measurable_const_smul _
  have hh : Measurable h := Measurable.of_eval fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have he : covariance_momentumQuotient = h ∘ f := by
    funext p i
    change ((p i / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      (((2 * Real.pi)⁻¹ * p i : ℝ) : UnitAddCircle)
    congr 1
    rw [div_eq_inv_mul]
  rw [he, ← Measure.map_map hh hf, subCube_map, Measure.map_smul _ hh.aemeasurable, unitCube_map]

end Phi44.Proofs
