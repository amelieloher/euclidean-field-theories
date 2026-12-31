module

public import SigmaModel.Statements.Bg.Lattice.CellPoincare
import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

/-!
# Variation of normalized cutoff cell indicators

The indicator tests in Paper 1, L8280–L8282.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.Bg

private def strip (a : Amb 2) (h : ℝ) (i : Fin 2) (v : ℝ) : Set (Amb 2) :=
  {x | ∀ j, x j ∈ Ico
    (if j = i ∧ 0 ≤ v then a j + h - v else a j)
    (if j = i ∧ v < 0 then a j - v else a j + h)}

private theorem volume_strip (a : Amb 2) {h : ℝ} (hh : 0 ≤ h) (i : Fin 2) (v : ℝ) :
    volume (strip a h i v) = ENNReal.ofReal (h * |v|) := by
  unfold strip
  rw [Cell.volume_rect, Fin.prod_univ_two, ENNReal.ofReal_mul hh]
  by_cases hv : 0 ≤ v
  · have hn : ¬ v < 0 := not_lt.mpr hv
    fin_cases i <;> simp [hv, hn, abs_of_nonneg hv, mul_comm]
  · have hn : v < 0 := lt_of_not_ge hv
    fin_cases i <;> simp [hv, hn, abs_of_neg hn, mul_comm]

private theorem lost_subset (a v : Amb 2) (h : ℝ) :
    planeCell a h \ (fun x => x + v) ⁻¹' planeCell a h ⊆
      ⋃ i : Fin 2, strip a h i (v i) := by
  classical
  rintro x ⟨hx, hv⟩
  change ¬ ∀ i, a i ≤ x i + v i ∧ x i + v i < a i + h at hv
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  refine mem_iUnion.mpr ⟨i, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    -- The sign identifies which of the two faces can be crossed.
    by_cases hvi : 0 ≤ v i
    · simp [hvi, not_lt.mpr hvi]
      exact ⟨by linarith [hi (by linarith [(hx i).1])], (hx i).2⟩
    · have hv' : v i < 0 := lt_of_not_ge hvi
      simp [hvi, hv']
      exact ⟨(hx i).1, by
        have hxi : x i + v i < a i := lt_of_not_ge fun h => (not_lt.mpr (hi h))
          (by linarith [(hx i).2])
        linarith⟩
  · simpa [hj] using hx j

private theorem volume_lost_le (a v : Amb 2) {h : ℝ} (hh : 0 ≤ h) :
    volume (planeCell a h \ (fun x => x + v) ⁻¹' planeCell a h) ≤
      ENNReal.ofReal (2 * h * ‖v‖) := by
  refine (measure_mono (lost_subset a v h)).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  simp_rw [volume_strip a hh]
  calc
    _ ≤ ∑ _ : Fin 2, ENNReal.ofReal (h * ‖v‖) := by
      refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) hh
    _ = _ := by
      rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem volume_gained_le (a v : Amb 2) {h : ℝ} (hh : 0 ≤ h) :
    volume ((fun x => x + v) ⁻¹' planeCell a h \ planeCell a h) ≤
      ENNReal.ofReal (2 * h * ‖v‖) := by
  let D := planeCell a h
  let S := D \ (fun x => x + -v) ⁻¹' D
  have hD := Cell.measurableSet_planeCell a h
  have hS : MeasurableSet S := hD.diff (hD.preimage (by fun_prop))
  have he : (fun x => x + v) ⁻¹' S = (fun x => x + v) ⁻¹' D \ D := by
    ext x
    simp [S, add_assoc]
  change volume ((fun x => x + v) ⁻¹' D \ D) ≤ _
  rw [← he, (measurePreserving_add_right volume v).measure_preimage hS.nullMeasurableSet]
  simpa only [norm_neg] using volume_lost_le a (-v) hh

private theorem cutoff_translation {χ : Amb 2 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hχ : ∀ x, |χ x| ≤ B) (hLip : ∀ x v, |χ (x + v) - χ x| ≤ B * ‖v‖)
    (a : Amb 2) {h : ℝ} (hh : 0 < h)
    (hf : Integrable ((planeCell a h).indicator fun x => χ x / h ^ 2)) :
    HasTranslationVariation ((planeCell a h).indicator fun x => χ x / h ^ 2)
      (4 * B * (1 + h⁻¹)) := by
  intro v
  classical
  let D := planeCell a h
  let T := (fun x => x + v) ⁻¹' D
  let f := D.indicator fun x => χ x / h ^ 2
  let b := B / h ^ 2
  let c := B * ‖v‖ / h ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD := Cell.measurableSet_planeCell a h
  have hT : MeasurableSet T := hD.preimage (by fun_prop)
  have hl := volume_lost_le a v hh.le
  have hg := volume_gained_le a v hh.le
  have hlFin : volume (D \ T) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  have hgFin : volume (T \ D) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg
  have hlReal : volume.real (D \ T) ≤ 2 * h * ‖v‖ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * h * ‖v‖)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  have hgReal : volume.real (T \ D) ≤ 2 * h * ‖v‖ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * h * ‖v‖)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
  let : IsFiniteMeasure (volume.restrict D) := Cell.finiteMeasure_planeCell a hh.le
  let : IsFiniteMeasure (volume.restrict (D \ T)) := isFiniteMeasure_restrict.mpr hlFin
  let : IsFiniteMeasure (volume.restrict (T \ D)) := isFiniteMeasure_restrict.mpr hgFin
  have hi₁ : Integrable (D.indicator fun _ => c) :=
    (integrable_indicator_iff hD).2 (integrable_const c)
  have hi₂ : Integrable ((D \ T).indicator fun _ => b) :=
    (integrable_indicator_iff (hD.diff hT)).2 (integrable_const b)
  have hi₃ : Integrable ((T \ D).indicator fun _ => b) :=
    (integrable_indicator_iff (hT.diff hD)).2 (integrable_const b)
  have hd : Integrable fun x => |f (x + v) - f x| :=
    ((hf.comp_add_right v).sub hf).abs
  have hpt (x : Amb 2) : |f (x + v) - f x| ≤ D.indicator (fun _ => c) x
      + (D \ T).indicator (fun _ => b) x + (T \ D).indicator (fun _ => b) x := by
    by_cases hx : x ∈ D <;> by_cases ht : x ∈ T
    · simp [f, hx, show x + v ∈ D from ht, ht, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg h)]
      exact div_le_div_of_nonneg_right (hLip x v) (sq_nonneg _)
    · simp [f, hx, show x + v ∉ D from ht, ht, abs_div, abs_of_nonneg (sq_nonneg h)]
      exact (div_le_div_of_nonneg_right (hχ x) (sq_nonneg _)).trans (le_add_of_nonneg_left hc)
    · simp [f, hx, show x + v ∈ D from ht, ht, abs_div, abs_of_nonneg (sq_nonneg h)]
      exact div_le_div_of_nonneg_right (hχ (x + v)) (sq_nonneg _)
    · simp [f, hx, show x + v ∉ D from ht, ht]
  calc
    _ ≤ ∫ x, D.indicator (fun _ => c) x + (D \ T).indicator (fun _ => b) x
        + (T \ D).indicator (fun _ => b) x :=
      integral_mono hd ((hi₁.add hi₂).add hi₃) hpt
    _ = h ^ 2 * c + volume.real (D \ T) * b + volume.real (T \ D) * b := by
      change (∫ x, (D.indicator (fun _ => c) + (D \ T).indicator (fun _ => b)
        + (T \ D).indicator (fun _ => b)) x) = _
      rw [integral_add' (hi₁.add hi₂) hi₃, integral_add' hi₁ hi₂, integral_indicator_const _ hD,
        integral_indicator_const _ (hD.diff hT), integral_indicator_const _ (hT.diff hD),
        Cell.volumeReal_planeCell a hh.le]
      rfl
    _ ≤ h ^ 2 * c + (2 * h * ‖v‖) * b + (2 * h * ‖v‖) * b := by gcongr
    _ ≤ _ := by
      dsimp only [b, c]
      have hpos : 0 ≤ B * ‖v‖ := by positivity
      field_simp
      nlinarith only [mul_nonneg hpos hh.le]

theorem CellCutoffVariation.proof : CellCutoffVariation.Stmt := by
  refine ⟨4, by norm_num, ?_⟩
  intro χ B hχ hbounds a h hh
  let D := planeCell a h
  let g := fun x => χ x / h ^ 2
  let f := D.indicator g
  have hD := Cell.measurableSet_planeCell a h
  have hB := (abs_nonneg _).trans (hbounds a).1
  let : IsFiniteMeasure (volume.restrict D) := Cell.finiteMeasure_planeCell a hh.le
  have hgc : Continuous g := hχ.continuous.div_const _
  have hgb (x) : |g x| ≤ B / h ^ 2 := by
    dsimp [g]
    rw [abs_div, abs_of_nonneg (sq_nonneg h)]
    exact div_le_div_of_nonneg_right (hbounds x).1 (sq_nonneg _)
  have hm : MemLp g 2 (volume.restrict D) :=
    MemLp.of_bound hgc.aestronglyMeasurable (B / h ^ 2) (ae_of_all _ hgb)
  have hi : Integrable f := (integrable_indicator_iff hD).2 (hm.integrable (by norm_num))
  refine ⟨hi, (memLp_indicator_iff_restrict hD).2 hm, ?_, ?_,
    cutoff_translation hB (fun x => (hbounds x).1) ?_ a hh hi⟩
  · change (∫ x, |f x|) ≤ B
    have he (x) : |f x| = D.indicator (fun y => |g y|) x := by
      by_cases hx : x ∈ D <;> simp [f, hx]
    simp_rw [he]
    rw [integral_indicator hD]
    calc
      _ ≤ ∫ _ in D, B / h ^ 2 :=
        integral_mono (hm.integrable (by norm_num)).abs (integrable_const _) hgb
      _ = _ := by
        rw [setIntegral_const, Cell.volumeReal_planeCell a hh.le, smul_eq_mul]
        field_simp
  · change (∫ x, |f x| ^ 2) ≤ B ^ 2 / h ^ 2
    have he (x) : |f x| ^ 2 = D.indicator (fun y => g y ^ 2) x := by
      by_cases hx : x ∈ D <;> simp [f, hx]
    simp_rw [he]
    rw [integral_indicator hD]
    calc
      _ ≤ ∫ _ in D, (B / h ^ 2) ^ 2 := by
        refine integral_mono hm.integrable_sq (integrable_const _) fun x => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hgb x) 2
      _ = _ := by
        rw [setIntegral_const, Cell.volumeReal_planeCell a hh.le, smul_eq_mul]
        field_simp
  · intro x v
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hχ.differentiable one_ne_zero z) (fun z _ => (hbounds z).2)
        (convex_univ : Convex ℝ (univ : Set (Amb 2))) (mem_univ x) (mem_univ (x + v))

end SigmaModel.Bg
