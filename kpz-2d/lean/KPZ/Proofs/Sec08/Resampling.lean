module

public import KPZ.Statements.Sec09b.Resampling
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Proof of the resampling Lemma 8.9

We write `Z = (M_i, M'_i)_i` and `Z̃ = (M̃_i, M'_i)_i`;
the hypothesis says that `Z` and `Z̃` have the same law.  With `Φ_i = 1 - M'_i/M_i` and
`Φ̃_i = 1 - M'_i/M̃_i`, off the event `Bad` where some `Φ_i` or `Φ̃_i` exceeds `1/2` one has
`|U - Ũ| ≤ 2 ∑_i (Φ_i + Φ̃_i)`, which gives the first term (`‖Φ_i‖₂ ≤ φ_i^{1/2}`, as `0 ≤ Φ_i ≤ 1`,
and equal laws).  By Markov, `P(Bad) ≤ 4 ∑ φ_i`; on `Bad` use Hölder with exponents `(4, 4, 2)` and
`‖U - Ũ‖₄ ≤ 2 ‖U‖₄`.  All norms are extended, which is why `‖U‖₄ = ∞` needs no case split.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Resampling

section Law

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  {Z Zt : Ω → α}

private theorem eLpNorm_comp_eq (hZ : AEMeasurable Z P) (hZt : AEMeasurable Zt P)
    (hlaw : P.map Z = P.map Zt) {f : α → ℝ} (hf : Measurable f) (r : ℝ≥0∞) :
    eLpNorm (f ∘ Zt) r P = eLpNorm (f ∘ Z) r P := by
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable hZt,
    ← eLpNorm_map_measure hf.aestronglyMeasurable hZ, hlaw]

private theorem measure_preimage_eq (hZ : AEMeasurable Z P) (hZt : AEMeasurable Zt P)
    (hlaw : P.map Z = P.map Zt) {S : Set α} (hS : MeasurableSet S) :
    P (Zt ⁻¹' S) = P (Z ⁻¹' S) := by
  rw [← Measure.map_apply_of_aemeasurable hZt hS, ← Measure.map_apply_of_aemeasurable hZ hS, hlaw]

private theorem ae_mem_of_law (hZ : AEMeasurable Z P) (hZt : AEMeasurable Zt P)
    (hlaw : P.map Z = P.map Zt) {S : Set α} (hS : MeasurableSet S) (h : ∀ᵐ ω ∂P, Z ω ∈ S) :
    ∀ᵐ ω ∂P, Zt ω ∈ S := by
  rw [ae_iff] at h ⊢
  have h' : P (Z ⁻¹' Sᶜ) = 0 := h
  show P (Zt ⁻¹' Sᶜ) = 0
  rw [measure_preimage_eq hZ hZt hlaw hS.compl]
  exact h'

end Law

section Analytic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_of_unit {F : Ω → ℝ} (hF : AEMeasurable F P) (h0 : ∀ᵐ ω ∂P, 0 ≤ F ω)
    (h1 : ∀ᵐ ω ∂P, F ω ≤ 1) : Integrable F P :=
  Integrable.mono' (integrable_const (1 : ℝ)) hF.aestronglyMeasurable (by
    filter_upwards [h0, h1] with ω a b
    rw [Real.norm_eq_abs, abs_of_nonneg a]
    exact b)

/-- `‖F‖₂ ≤ (E F)^{1/2}` for `0 ≤ F ≤ 1`. -/
private theorem eLpNorm_two_le {F : Ω → ℝ} (hF : AEMeasurable F P) (h0 : ∀ᵐ ω ∂P, 0 ≤ F ω)
    (h1 : ∀ᵐ ω ∂P, F ω ≤ 1) :
    eLpNorm F 2 P ≤ ENNReal.ofReal (Real.sqrt (∫ ω, F ω ∂P)) := by
  have hint := integrable_of_unit hF h0 h1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF.aestronglyMeasurable]
  have h2 : (∫⁻ ω, ‖F ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P) ≤ ENNReal.ofReal (∫ ω, F ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint h0]
    refine lintegral_mono_ae ?_
    filter_upwards [h0, h1] with ω a b
    rw [Real.enorm_eq_ofReal a, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg a (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.rpow_two]; nlinarith)
  calc (∫⁻ ω, ‖F ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P) ^ (1 / (2 : ℝ≥0∞).toReal)
      ≤ (ENNReal.ofReal (∫ ω, F ω ∂P)) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.rpow_le_rpow h2 (by simp)
    _ = ENNReal.ofReal (Real.sqrt (∫ ω, F ω ∂P)) := by
        rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae h0)
          (by norm_num), Real.sqrt_eq_rpow, one_div]

/-- Markov: `P(F > 1/2) ≤ 2 E F` for `0 ≤ F ≤ 1`. -/
private theorem measure_half_le {F : Ω → ℝ} (hF : AEMeasurable F P) (h0 : ∀ᵐ ω ∂P, 0 ≤ F ω)
    (h1 : ∀ᵐ ω ∂P, F ω ≤ 1) :
    P {ω | 1 / 2 < F ω} ≤ ENNReal.ofReal (2 * ∫ ω, F ω ∂P) := by
  have hint := integrable_of_unit hF h0 h1
  have h := mul_meas_ge_le_lintegral₀ (μ := P) (f := fun ω => ENNReal.ofReal (F ω))
    hF.ennreal_ofReal (ENNReal.ofReal (1 / 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint h0] at h
  have hsub : {ω | 1 / 2 < F ω} ⊆ {ω | ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (F ω)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
  calc P {ω | 1 / 2 < F ω}
      = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * P {ω | 1 / 2 < F ω}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) *
          P {ω | ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (F ω)}) := by
        gcongr
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (∫ ω, F ω ∂P) := by gcongr
    _ = ENNReal.ofReal (2 * ∫ ω, F ω ∂P) := (ENNReal.ofReal_mul (by norm_num)).symm

end Analytic

section Pointwise

private theorem unit_of_le {m m' : ℝ} (h : 0 < m' ∧ m' ≤ m) :
    0 ≤ 1 - m' / m ∧ 1 - m' / m ≤ 1 := by
  obtain ⟨h0, h1⟩ := h
  have hm : 0 < m := lt_of_lt_of_le h0 h1
  exact ⟨by linarith [(div_le_one hm).2 h1], by linarith [div_pos h0 hm]⟩

private theorem abs_log_le {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) :
    |Real.log x| ≤ 2 * (1 - x) := by
  have hx : 0 < x := by linarith
  have hl : Real.log x ≤ 0 := Real.log_nonpos hx.le h2
  rw [abs_of_nonpos hl]
  have h3 := Real.one_sub_inv_le_log_of_pos hx
  have h4 : x⁻¹ - 1 ≤ 2 * (1 - x) := by
    rw [inv_eq_one_div, div_sub_one hx.ne', div_le_iff₀ hx]
    nlinarith
  linarith

private theorem log_diff_le {m m' mt : ℝ} (h1 : 0 < m' ∧ m' ≤ m) (h2 : 0 < m' ∧ m' ≤ mt)
    (g1 : 1 - m' / m ≤ 1 / 2) (g2 : 1 - m' / mt ≤ 1 / 2) :
    |Real.log m - Real.log mt| ≤ 2 * ((1 - m' / m) + (1 - m' / mt)) := by
  obtain ⟨a0, a1⟩ := h1
  obtain ⟨b0, b1⟩ := h2
  have hm : 0 < m := lt_of_lt_of_le a0 a1
  have hmt : 0 < mt := lt_of_lt_of_le b0 b1
  have key : Real.log m - Real.log mt = Real.log (m' / mt) - Real.log (m' / m) := by
    rw [Real.log_div a0.ne' hm.ne', Real.log_div a0.ne' hmt.ne']
    ring
  rw [key]
  have c1 := abs_log_le (x := m' / m) (by linarith) ((div_le_one hm).2 a1)
  have c2 := abs_log_le (x := m' / mt) (by linarith) ((div_le_one hmt).2 b1)
  linarith [abs_sub (Real.log (m' / mt)) (Real.log (m' / m))]

end Pointwise

private instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

private theorem resampling_main : Resampling.Stmt := by
  intro Ω _ P _ n M M' Mt σ hM hM' hMt hval hlaw hσ U Ut φ
  classical
  let g : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i w => 1 - (w i).2 / (w i).1
  let u : (Fin n → ℝ × ℝ) → ℝ := fun w => ∑ i, σ i * Real.log (w i).1
  let Z : Ω → (Fin n → ℝ × ℝ) := fun ω i => (M i ω, M' i ω)
  let Zt : Ω → (Fin n → ℝ × ℝ) := fun ω i => (Mt i ω, M' i ω)
  have hg : ∀ i, Measurable (g i) := fun i => by fun_prop
  have hu : Measurable u := by fun_prop
  have hZ : AEMeasurable Z P := aemeasurable_pi_iff.2 fun i => (hM i).prodMk (hM' i)
  have hZt : AEMeasurable Zt P := aemeasurable_pi_iff.2 fun i => (hMt i).prodMk (hM' i)
  have hlaw' : P.map Z = P.map Zt := hlaw
  -- the set of admissible values
  let V : Set (Fin n → ℝ × ℝ) := {w | ∀ i, 0 < (w i).2 ∧ (w i).2 ≤ (w i).1}
  have hV : MeasurableSet V := by
    simp only [V, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have m1 : Measurable fun w : Fin n → ℝ × ℝ => (w i).1 := measurable_fst.comp (measurable_pi_apply i)
    have m2 : Measurable fun w : Fin n → ℝ × ℝ => (w i).2 := measurable_snd.comp (measurable_pi_apply i)
    exact (measurableSet_lt measurable_const m2).inter (measurableSet_le m2 m1)
  have hvZ : ∀ᵐ ω ∂P, Z ω ∈ V := ae_all_iff.2 hval
  have hvZt : ∀ᵐ ω ∂P, Zt ω ∈ V := ae_mem_of_law hZ hZt hlaw' hV hvZ
  have hUZ : ∀ ω, U ω = u (Z ω) := fun ω => rfl
  have hUtZ : ∀ ω, Ut ω = u (Zt ω) := fun ω => rfl
  have hφ : ∀ i, φ i = ∫ ω, g i (Z ω) ∂P := fun i => rfl
  -- bounds for `Φ_i`
  have hgZ0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ g i (Z ω) := fun i => by
    filter_upwards [hvZ] with ω h using (unit_of_le (h i)).1
  have hgZ1 : ∀ i, ∀ᵐ ω ∂P, g i (Z ω) ≤ 1 := fun i => by
    filter_upwards [hvZ] with ω h using (unit_of_le (h i)).2
  have hgZm : ∀ i, AEMeasurable (fun ω => g i (Z ω)) P := fun i => (hg i).comp_aemeasurable hZ
  have hgZtm : ∀ i, AEMeasurable (fun ω => g i (Zt ω)) P := fun i => (hg i).comp_aemeasurable hZt
  have hφ0 : ∀ i, 0 ≤ φ i := fun i => by
    rw [hφ]; exact integral_nonneg_of_ae (hgZ0 i)
  have hL2 : ∀ i, eLpNorm (fun ω => g i (Z ω)) 2 P ≤ ENNReal.ofReal (Real.sqrt (φ i)) := fun i => by
    rw [hφ]; exact eLpNorm_two_le (hgZm i) (hgZ0 i) (hgZ1 i)
  have hL2t : ∀ i, eLpNorm (fun ω => g i (Zt ω)) 2 P ≤ ENNReal.ofReal (Real.sqrt (φ i)) :=
    fun i => by
      have := eLpNorm_comp_eq hZ hZt hlaw' (hg i) 2
      exact (le_of_eq this).trans (hL2 i)
  -- the bad event
  let A : Fin n → Set (Fin n → ℝ × ℝ) := fun i => {w | 1 / 2 < g i w}
  have hA : ∀ i, MeasurableSet (A i) := fun i => measurableSet_lt measurable_const (hg i)
  let Bad : Set Ω := {ω | ∃ i, 1 / 2 < g i (Z ω) ∨ 1 / 2 < g i (Zt ω)}
  have hBad : NullMeasurableSet Bad P := by
    have hV2 : AEMeasurable (fun ω => (Z ω, Zt ω)) P := hZ.prodMk hZt
    have hB2 : MeasurableSet {p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) |
        ∃ i, 1 / 2 < g i p.1 ∨ 1 / 2 < g i p.2} := by
      simp only [Set.ofPred_exists, Set.ofPred_or]
      exact MeasurableSet.iUnion fun i => (measurableSet_lt measurable_const
        ((hg i).comp measurable_fst)).union (measurableSet_lt measurable_const
        ((hg i).comp measurable_snd))
    exact hV2.nullMeasurableSet_preimage hB2
  have hPBad : P Bad ≤ ENNReal.ofReal (4 * ∑ i, φ i) := by
    have hsub : Bad ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), (Z ⁻¹' A i ∪ Zt ⁻¹' A i) := by
      intro ω ⟨i, hi⟩
      simp only [Set.mem_iUnion]
      exact ⟨i, Finset.mem_univ i, hi⟩
    have hterm : ∀ i, P (Z ⁻¹' A i ∪ Zt ⁻¹' A i) ≤ ENNReal.ofReal (4 * φ i) := fun i => by
      refine (measure_union_le _ _).trans ?_
      rw [measure_preimage_eq hZ hZt hlaw' (hA i)]
      have h1 : P (Z ⁻¹' A i) ≤ ENNReal.ofReal (2 * φ i) := by
        rw [hφ]; exact measure_half_le (hgZm i) (hgZ0 i) (hgZ1 i)
      calc P (Z ⁻¹' A i) + P (Z ⁻¹' A i) ≤ ENNReal.ofReal (2 * φ i) + ENNReal.ofReal (2 * φ i) :=
            add_le_add h1 h1
        _ = ENNReal.ofReal (4 * φ i) := by
            rw [← ENNReal.ofReal_add (by linarith [hφ0 i]) (by linarith [hφ0 i])]
            congr 1; ring
    calc P Bad ≤ P (⋃ i ∈ (Finset.univ : Finset (Fin n)), (Z ⁻¹' A i ∪ Zt ⁻¹' A i)) :=
          measure_mono hsub
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), P (Z ⁻¹' A i ∪ Zt ⁻¹' A i) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ i, ENNReal.ofReal (4 * φ i) := Finset.sum_le_sum fun i _ => hterm i
      _ = ENNReal.ofReal (4 * ∑ i, φ i) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [hφ0 i]), Finset.mul_sum]
  -- the good part
  have hUm : AEMeasurable U P := hu.comp_aemeasurable hZ
  have hUtm : AEMeasurable Ut P := hu.comp_aemeasurable hZt
  have hDm : AEMeasurable (U - Ut) P := hUm.sub hUtm
  let H : Ω → ℝ := ∑ i, ((2 : ℝ) • (fun ω => g i (Z ω)) + (2 : ℝ) • (fun ω => g i (Zt ω)))
  have hH : ∀ ω, H ω = ∑ i, (2 * g i (Z ω) + 2 * g i (Zt ω)) := fun ω => by
    simp [H, Finset.sum_apply]
  have hpt : ∀ᵐ ω ∂P, ‖Badᶜ.indicator (U - Ut) ω‖ ≤ ‖H ω‖ := by
    filter_upwards [hvZ, hvZt] with ω h1 h2
    by_cases hb : ω ∈ Bad
    · rw [Set.indicator_of_notMem (by simpa using hb)]
      simp
    · rw [Set.indicator_of_mem (show ω ∈ Badᶜ from hb)]
      have hb' : ∀ i, g i (Z ω) ≤ 1 / 2 ∧ g i (Zt ω) ≤ 1 / 2 := fun i =>
        ⟨not_lt.1 fun h => hb ⟨i, Or.inl h⟩, not_lt.1 fun h => hb ⟨i, Or.inr h⟩⟩
      have hH0 : 0 ≤ H ω := by
        rw [hH]
        exact Finset.sum_nonneg fun i _ => by
          linarith [(unit_of_le (h1 i)).1, (unit_of_le (h2 i)).1]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hH0, hH]
      have e : U ω - Ut ω = ∑ i, σ i * (Real.log (M i ω) - Real.log (Mt i ω)) := by
        simp [U, Ut, mul_sub, Finset.sum_sub_distrib]
      rw [Pi.sub_apply, e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have := log_diff_le (h1 i) (h2 i) (hb' i).1 (hb' i).2
      have h3 : |σ i| * |Real.log (M i ω) - Real.log (Mt i ω)| ≤
          1 * |Real.log (M i ω) - Real.log (Mt i ω)| :=
        mul_le_mul_of_nonneg_right (hσ i) (abs_nonneg _)
      change |σ i| * |Real.log (M i ω) - Real.log (Mt i ω)| ≤
        2 * (1 - M' i ω / M i ω) + 2 * (1 - M' i ω / Mt i ω)
      linarith
  have hGood : eLpNorm (Badᶜ.indicator (U - Ut)) 2 P ≤
      ENNReal.ofReal (4 * ∑ i, Real.sqrt (φ i)) := by
    refine (eLpNorm_mono_ae (hDm.aestronglyMeasurable.indicator₀ hBad.compl) hpt).trans ?_
    have h2e : ‖(2 : ℝ)‖ₑ = 2 := by
      rw [Real.enorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat]
    have hterm : ∀ i, eLpNorm ((2 : ℝ) • (fun ω => g i (Z ω)) + (2 : ℝ) • (fun ω => g i (Zt ω)))
        2 P ≤ ENNReal.ofReal (4 * Real.sqrt (φ i)) := fun i => by
      refine (eLpNorm_add_le (by norm_num)).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul, h2e]
      calc 2 * eLpNorm (fun ω => g i (Z ω)) 2 P + 2 * eLpNorm (fun ω => g i (Zt ω)) 2 P
          ≤ 2 * ENNReal.ofReal (Real.sqrt (φ i)) + 2 * ENNReal.ofReal (Real.sqrt (φ i)) :=
            add_le_add (by gcongr; exact hL2 i) (by gcongr; exact hL2t i)
        _ = ENNReal.ofReal (4 * Real.sqrt (φ i)) := by
            rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
            norm_num
    calc eLpNorm H 2 P ≤ ∑ i, eLpNorm ((2 : ℝ) • (fun ω => g i (Z ω)) +
            (2 : ℝ) • (fun ω => g i (Zt ω))) 2 P := eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ i, ENNReal.ofReal (4 * Real.sqrt (φ i)) := Finset.sum_le_sum fun i _ => hterm i
      _ = ENNReal.ofReal (4 * ∑ i, Real.sqrt (φ i)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.mul_sum]
  -- the bad part
  have hD4 : eLpNorm (U - Ut) 4 P ≤ 2 * eLpNorm U 4 P := by
    have h1 : eLpNorm Ut 4 P = eLpNorm U 4 P := eLpNorm_comp_eq hZ hZt hlaw' hu 4
    calc eLpNorm (U - Ut) 4 P ≤ eLpNorm U 4 P + eLpNorm Ut 4 P := eLpNorm_sub_le (by norm_num)
      _ = 2 * eLpNorm U 4 P := by rw [h1, two_mul]
  have hι : eLpNorm (Bad.indicator fun _ => (1 : ℝ)) 4 P ≤
      ENNReal.ofReal ((4 * ∑ i, φ i) ^ (1 / 4 : ℝ)) := by
    rw [eLpNorm_indicator_const hBad (by norm_num) (by simp), ENNReal.toReal_ofNat]
    have h1 : P Bad ^ (1 / (4 : ℝ)) ≤ ENNReal.ofReal (4 * ∑ i, φ i) ^ (1 / (4 : ℝ)) :=
      ENNReal.rpow_le_rpow hPBad (by norm_num)
    have hs : 0 ≤ 4 * ∑ i, φ i := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hφ0 i
      linarith
    rw [ENNReal.ofReal_rpow_of_nonneg hs (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
    simpa using h1
  have hBadPart : eLpNorm (Bad.indicator (U - Ut)) 2 P ≤
      ENNReal.ofReal (2 * (4 * ∑ i, φ i) ^ (1 / 4 : ℝ)) * eLpNorm U 4 P := by
    have e1 : Bad.indicator (U - Ut) = (Bad.indicator fun _ => (1 : ℝ)) • (U - Ut) := by
      funext ω
      by_cases hω : ω ∈ Bad <;> simp [hω]
    rw [e1]
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      (aestronglyMeasurable_const.indicator₀ hBad) hDm.aestronglyMeasurable).trans ?_
    calc eLpNorm (Bad.indicator fun _ => (1 : ℝ)) 4 P * eLpNorm (U - Ut) 4 P
        ≤ ENNReal.ofReal ((4 * ∑ i, φ i) ^ (1 / 4 : ℝ)) * (2 * eLpNorm U 4 P) := mul_le_mul' hι hD4
      _ = ENNReal.ofReal (2 * (4 * ∑ i, φ i) ^ (1 / 4 : ℝ)) * eLpNorm U 4 P := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
  have hsplit : U - Ut = Bad.indicator (U - Ut) + Badᶜ.indicator (U - Ut) :=
    (Set.indicator_self_add_compl Bad (U - Ut)).symm
  calc eLpNorm (U - Ut) 2 P
      = eLpNorm (Bad.indicator (U - Ut) + Badᶜ.indicator (U - Ut)) 2 P := by rw [← hsplit]
    _ ≤ eLpNorm (Bad.indicator (U - Ut)) 2 P + eLpNorm (Badᶜ.indicator (U - Ut)) 2 P :=
        eLpNorm_add_le (by norm_num)
    _ ≤ _ := by rw [add_comm]; exact add_le_add hGood hBadPart

end KPZ.Resampling

/-- **Lemma 8.9** (Resampling). -/
public theorem KPZ.resampling : KPZ.Resampling.Stmt := KPZ.Resampling.resampling_main
