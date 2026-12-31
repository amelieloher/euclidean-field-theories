module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
import Mathlib.MeasureTheory.Function.Floor

/-! # FieldLevelZero (L7914–L7917)

The amplitude conversion and the exact microscopic grid partition.
-/

public section

open MeasureTheory

namespace SigmaModel

namespace FieldValueProof

theorem amplitude (n : ℕ) (hn : 3 ≤ n) (β B b : ℝ)
    (hβ : 0 < β) (hB : 0 < B) (hb : 0 < b) :
    Real.sqrt (β / mobilityScale n β B) * mobAmplitude n β b =
      Real.sqrt b * (b / B) ^ (((n : ℝ) - 2)⁻¹ / 2) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have he : spinNu n 1 = (1 + ((n : ℝ) - 2)⁻¹) / 2 := by
    unfold spinNu harmonicExponent
    push_cast
    field_simp [show (n : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [mobAmplitude, spinAmplitude, he, mobilityScale, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow]
  rw [Real.rpow_def_of_pos (div_pos hβ (Real.rpow_pos_of_pos (div_pos hB hβ) _)),
    Real.rpow_def_of_pos (div_pos hb hβ), Real.rpow_def_of_pos hb,
    Real.rpow_def_of_pos (div_pos hb hB), ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_div hβ.ne' (Real.rpow_pos_of_pos (div_pos hB hβ) _).ne',
    Real.log_rpow (div_pos hB hβ), Real.log_div hB.ne' hβ.ne',
    Real.log_div hb.ne' hβ.ne', Real.log_div hb.ne' hB.ne']
  ring

private theorem site_on_cell {R : ℕ} {r : ℝ} (hr : 0 < r)
    (z : Lattice) (x : E2) (hx : x ∈ Bg.gridCell 0 (1 / r) z) :
    rescaledSite R r x = fieldCorner R R 1 z := by
  have h := (Bg.Cell.mem_gridCell_iff 0 x (one_div_pos.mpr hr) z).mp hx
  have h' (i : Fin 2) : ⌊r * x i⌋ = z i := by
    simpa [div_div_eq_mul_div, div_one, mul_comm] using h i
  simp [rescaledSite, fieldCorner, Bg.reduceSite, h']

private theorem level_zero_sum {R n : ℕ} [NeZero R] (r : ℝ) (hr : 0 < r)
    (f : E2 → ℝ) (hf : Integrable f) (q : Config (Site R R) n) :
    (∑' z : Lattice, fieldWeight (1 / r) f z •
      (q (fieldCorner R R 1 z) : Amb n)) =
      ∫ x, f x • (q (rescaledSite R r x) : Amb n) := by
  let g : E2 → Amb n := fun x => (q (rescaledSite R r x) : Amb n)
  have hsite : Measurable (rescaledSite R r) := by
    unfold rescaledSite
    have hc : Measurable (fun z : ℤ => (z : ZMod R)) := measurable_of_countable _
    have hcoord (i : Fin 2) : Measurable (fun x : E2 => (⌊r * x i⌋ : ℤ)) :=
      (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable).floor
    exact (hc.comp (hcoord 0)).prodMk (hc.comp (hcoord 1))
  have hg : Measurable g :=
    (measurable_of_countable (fun a : Site R R => (q a : Amb n))).comp hsite
  have hfg : Integrable (fun x => f x • g x) := by
    apply Integrable.mono' hf.norm (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    exact ae_of_all _ fun x => by simp [g, norm_smul]
  have hs : HasSum (fun z => ∫ x in Bg.gridCell 0 (1 / r) z, f x • g x)
      (∫ x, f x • g x) := by
    simpa only [Bg.Cell.iUnion_gridCell 0 (one_div_pos.mpr hr), Measure.restrict_univ] using
      hasSum_integral_iUnion (Bg.Cell.measurableSet_gridCell 0 (1 / r))
        (Bg.Cell.disjoint_gridCell 0 (one_div_pos.mpr hr)) hfg.integrableOn
  change _ = ∫ x, f x • g x
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro z
  rw [fieldWeight, Bg.cellMass]
  rw [← integral_smul_const]
  apply setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _)
  intro x hx
  simp [g, site_on_cell hr z x hx]

end FieldValueProof

theorem FieldLevelZero.proof : FieldLevelZero.Stmt := by
  refine ⟨FieldValueProof.amplitude, ?_⟩
  intro n L R _ _ _ β r B hβ hr _ S hS f A V hf q
  have hAmp : mobAmplitude n β β = 1 := by
    simp [mobAmplitude, spinAmplitude, div_self hβ.ne']
  have hsq (a : Site R R) : square a 1 = {a} := by simp [square]
  unfold fieldLevelAverage fieldSpinValue rescaledField
  simp only [hS, hAmp, mul_one, pow_zero, hsq, mobMean, Finset.card_singleton,
    Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]
  rw [FieldValueProof.level_zero_sum r hr f hf.2.1 q, ← integral_smul]
  congr 1
  funext x
  rw [smul_comm]

end SigmaModel
