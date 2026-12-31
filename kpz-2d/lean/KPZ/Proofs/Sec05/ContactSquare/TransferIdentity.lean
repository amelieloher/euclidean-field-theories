module

public import KPZ.Proofs.Sec05.ContactSquare.TestCoordinates
public import KPZ.Proofs.Sec05.ContactSquare.NearContacts
import KPZ.Proofs.Sec05.ContactSquare.Separation
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec05.Trial.Transfer

/-!
# Integral of the two contact profiles

The change of variables from Step 2 of the proof of Proposition 5.13 and the test support give
the center-box integral with both signed profile factors. All integrals
in this change of variables are Bochner integrals of integrable functions.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.ContactSquare

public theorem centerConfigMeasure_eq_restrict (l : ℝ≥0∞) (R : ℝ) (k : ℕ) :
    centerConfigMeasure l R k =
      ((volume : Measure (Fin k → Plane)).restrict (cellPi l k)).restrict
        (univ.pi fun _ : Fin k => {x | torusNorm l x ≤ R}) := by
  rw [cellPi, volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  rfl

private theorem centerIndices_surjective {m n : ℕ} (e : ContactLabels m ≃ Fin n) :
    Function.Surjective (contactCenterIndex e) := by
  intro j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    exact ⟨e (.inl j), by simp [contactCenterIndex]⟩
  | inr j =>
    exact ⟨e (.inr (.inr j)), by simp [contactCenterIndex]⟩

private theorem centers_in_box {m n : ℕ} (e : ContactLabels m ≃ Fin n) {l : ℝ≥0∞}
    {y : Fin (2 + m) → Plane} {z : Fin 2 → Plane} {ρ R : ℝ} (hz : ∀ j, ‖z j‖ < ρ)
    (hX : ∀ i, torusNorm l (contactPositions e y z i) ≤ R - ρ / 2) :
    ∀ j, torusNorm l (y j) ≤ R := by
  intro j
  obtain ⟨i, rfl⟩ := centerIndices_surjective e j
  have hd := positions_close_to_center e y z hz i
  have hh := Metric.infDist_le_infDist_add_dist (s := lattice l)
    (x := y (contactCenterIndex e i)) (y := contactPositions e y z i)
  rw [dist_comm, dist_eq_norm] at hh
  have hi := hX i
  change Metric.infDist _ (lattice l) ≤ _ at hi
  exact hh.trans (by linarith)

private theorem tensorSquare_support_positions {n : ℕ} {l : ℝ≥0∞}
    {g : (Fin (n + 2) → Plane) → ℝ} {S : ℝ}
    (hg : ∀ X, g X ≠ 0 → ∀ i, torusNorm l (X i) ≤ S)
    {X : Fin ((n + 2) + (n + 2)) → Plane} (hX : tensorSquare g X ≠ 0) :
    ∀ i, torusNorm l (X i) ≤ S := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hX
  intro i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i => exact hg _ h₁ i
  | inr i => exact hg _ h₂ i

/-- After putting the two prescribed profiles into the integration weights, the spatial
integral is a center-box integral of the normalized density. -/
public theorem tensor_transfer_contact_integral {η : Mollifier} {d v D : ℝ} {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) (hd : 0 < d) (hdD : 2 * d ≤ D)
    (hD : 2 * (9 / 8 * D) < 1)
    {n : ℕ} (g : (Fin (n + 2) → Plane) → ℝ) (hg : Continuous g) (hperg : IsPeriodicTest l g) (hg₀ : ∀ X, |g X| ≤ 1)
    {ρ R : ℝ} (hρ : 9 / 8 * D < ρ) (hR : 0 < R)
    (hgs : ∀ X, g X ≠ 0 → ∀ i, torusNorm l (X i) ≤ R - ρ / 2)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hχ₀ : ∀ z, ‖z‖ ≤ 1 → 1 ≤ χ z)
    (W : (Fin ((n + 2) + (n + 2)) → Plane) → ℝ)
    (hW : Measurable W) (hpW : IsPeriodicTest l W) {M : ℝ} (hbW : ∀ X, |W X| ≤ M)
    (hf : Integrable (fun z => planarDelta η d v D z * χ z)) :
    let k := 2 + (n + n)
    let e := tensorContactLabels n
    let ν := (volume : Measure Plane).restrict (cell l)
    let μ := centerConfigMeasure l R k
    let f := fun z => planarDelta η d v D z * χ z
    let H := fun p : (Fin k → Plane) × Plane × Plane =>
      let X := contactPositions e p.1 ![p.2.1, p.2.2]
      tensorSquare g X * W X / (χ p.2.1 * χ p.2.2)
    Measurable H ∧ Integrable (fun p => f p.2.1 * f p.2.2 * H p) (μ.prod (ν.prod ν)) ∧
    (∫ X in cellPi l ((n + 2) + (n + 2)), W X * tensorSquare (multiplierChange η d v l D g) X) =
      ∫ y, ∫ p, f p.1 * f p.2 * H (y, p) ∂ν.prod ν ∂μ := by
  intro k e ν μ f H
  have hl₀ := zero_lt_one.trans_le hl
  have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  have hM := (abs_nonneg (W 0)).trans (hbW 0)
  have hc : volume (cell l) < ⊤ := (measure_mono
    (KPZ.cell_subset_ball hl₀ hlt)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hc⟩
  let : IsFiniteMeasure μ := centerConfigMeasure_finite hl₀ hR _
  have hgsupp (z : Plane) (hz : f z ≠ 0) : ‖z‖ ≤ 9 / 8 * D := by
    by_contra! h
    exact hz (by unfold f; rw [planarDelta_vanishes η hd hdD h, zero_mul])
  have hχpos (z : Plane) (hz : f z ≠ 0) : 1 ≤ χ z :=
    hχ₀ z (by linarith [hgsupp z hz])
  let X (p : (Fin k → Plane) × Plane × Plane) := contactPositions e p.1 ![p.2.1, p.2.2]
  have hcont : Continuous X := by
    have hh : Continuous (fun p : (Fin k → Plane) × Plane × Plane =>
        (![p.2.1, p.2.2] : Fin 2 → Plane)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_snd.fst
      · exact continuous_snd.snd
    exact (contactPositions_contDiff e (k := 0)).continuous.comp (continuous_fst.prodMk hh)
  have htest : Measurable (tensorSquare g) := by
    have h₁ : Continuous (fun X : Fin ((n + 2) + (n + 2)) → Plane =>
        fun i : Fin (n + 2) => X (Fin.castAdd (n + 2) i)) :=
      continuous_pi fun _ => continuous_apply _
    have h₂ : Continuous (fun X : Fin ((n + 2) + (n + 2)) → Plane =>
        fun i : Fin (n + 2) => X (Fin.natAdd (n + 2) i)) :=
      continuous_pi fun _ => continuous_apply _
    exact ((hg.comp h₁).mul (hg.comp h₂)).measurable
  have hH : Measurable H := ((htest.comp hcont.measurable).mul (hW.comp hcont.measurable)).div
    ((hχ.measurable.comp measurable_snd.fst).mul (hχ.measurable.comp measurable_snd.snd))
  have hHb (p : (Fin k → Plane) × Plane × Plane) (h₁ : f p.2.1 ≠ 0) (h₂ : f p.2.2 ≠ 0) :
      |H p| ≤ M := by
    have hp : 1 ≤ χ p.2.1 * χ p.2.2 := by
      simpa only [one_mul] using mul_le_mul (hχpos p.2.1 h₁) (hχpos p.2.2 h₂) zero_le_one
        (zero_le_one.trans (hχpos p.2.1 h₁))
    change |tensorSquare g (X p) * W (X p) / (χ p.2.1 * χ p.2.2)| ≤ M
    rw [abs_div, abs_of_nonneg (show 0 ≤ χ p.2.1 * χ p.2.2 from zero_le_one.trans hp), abs_mul]
    exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hp).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (tensorSquare_abs_le hg₀ _)).trans (hbW _))
  have hI₀ : Integrable (fun p : Plane × Plane => |f p.1| * |f p.2|) (ν.prod ν) :=
    (hf.restrict.abs).mul_prod hf.restrict.abs
  have hI₁ : Integrable (fun p : (Fin k → Plane) × Plane × Plane =>
      M * (|f p.2.1| * |f p.2.2|)) (μ.prod (ν.prod ν)) :=
    (integrable_const M).mul_prod hI₀
  have hprod : Integrable (fun p : (Fin k → Plane) × Plane × Plane =>
      f p.2.1 * f p.2.2) (μ.prod (ν.prod ν)) := by
    have hνf : Integrable f ν := hf.restrict
    have H := (integrable_const (1 : ℝ) (μ := μ)).mul_prod (hνf.mul_prod hνf)
    simpa only [one_mul] using H
  have hI : Integrable (fun p => f p.2.1 * f p.2.2 * H p) (μ.prod (ν.prod ν)) := by
    apply hI₁.mono' (hprod.aestronglyMeasurable.mul hH.aestronglyMeasurable)
    apply ae_of_all
    intro p
    change ‖f p.2.1 * f p.2.2 * H p‖ ≤ M * (|f p.2.1| * |f p.2.2|)
    rw [Real.norm_eq_abs, abs_mul, abs_mul (f p.2.1), mul_comm M]
    by_cases h : f p.2.1 = 0 ∨ f p.2.2 = 0
    · rcases h with h | h <;> simp [h]
    · exact mul_le_mul_of_nonneg_left (hHb p (fun h₁ => h (Or.inl h₁))
        (fun h₂ => h (Or.inr h₂))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨hH, hI, ?_⟩
  let Q X := W X * tensorSquare (multiplierChange η d v l D g) X
  obtain ⟨hm, J, hJ⟩ := tensor_multiplier_measurable_bounded η hl₀ hlt hd hdD g hg hg₀
  have hQ : IsPeriodicTest l Q := by
    intro β hβ X
    unfold Q
    rw [hpW β hβ, tensor_multiplier_periodic η d v D l hperg β hβ]
  have hQb (X) : |Q X| ≤ M * J := by
    unfold Q
    rw [abs_mul]
    exact mul_le_mul (hbW X) (hJ X) (abs_nonneg _) hM
  change (∫ X in cellPi l _, Q X) = _
  have hQm : Measurable Q := hW.mul hm
  rw [integral_two_contact_coordinates e hl₀ hlt hQm hQ hQb]
  have he (y : Fin k → Plane) : (∫ z in cellPi l 2, Q (contactPositions e y z)) =
      ∫ p, f p.1 * f p.2 * H (y, p) ∂ν.prod ν := by
    let E := MeasurableEquiv.finTwoArrow (α := Plane)
    rw [← (measurePreserving_finTwoArrow ν).integral_comp E.measurableEmbedding
      (fun p => f p.1 * f p.2 * H (y, p))]
    have hEq : Measure.pi (fun _ : Fin 2 => ν) = (volume : Measure (Fin 2 → Plane)).restrict (cellPi l 2) := by
      rw [cellPi, volume_pi, Measure.restrict_pi_pi]
    rw [hEq]
    apply setIntegral_congr_fun (KPZ.Trial.measurableSet_cellPi l 2)
    intro z hz
    change W (contactPositions (tensorContactLabels n) y z) *
      tensorSquare (multiplierChange η d v l D g) (contactPositions (tensorContactLabels n) y z) = _
    rw [tensor_multiplier_in_contact_coordinates η hl₀ hlt hd hdD (hD.trans_le hL) g y z hz]
    change W (contactPositions e y z) * (tensorSquare g (contactPositions e y z) *
        (planarDelta η d v D (z 0) * planarDelta η d v D (z 1))) = _
    have hzv : (![z 0, z 1] : Fin 2 → Plane) = z := by
      funext j
      fin_cases j <;> rfl
    change _ = f (z 0) * f (z 1) *
      (tensorSquare g (contactPositions e y ![z 0, z 1]) *
        W (contactPositions e y ![z 0, z 1]) / (χ (z 0) * χ (z 1)))
    rw [hzv]
    by_cases h : planarDelta η d v D (z 0) = 0 ∨ planarDelta η d v D (z 1) = 0
    · rcases h with h | h <;> simp [f, h]
    · have hpos (j : Fin 2) (hj : planarDelta η d v D (z j) ≠ 0) : 0 < χ (z j) := by
        apply zero_lt_one.trans_le (hχ₀ _ ?_)
        by_contra! hh
        exact hj (planarDelta_vanishes η hd hdD (by linarith))
      have h₁ := (hpos 0 (fun h₁ => h (Or.inl h₁))).ne'
      have h₂ := (hpos 1 (fun h₂ => h (Or.inr h₂))).ne'
      unfold f
      field_simp [h₁, h₂]
  simp_rw [he]
  rw [show μ = _ from centerConfigMeasure_eq_restrict l R k]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hY (p : Plane × Plane) : f p.1 * f p.2 * H (y, p) = 0 := by
    by_cases h : f p.1 = 0 ∨ f p.2 = 0
    · rcases h with h | h <;> simp [h]
    have hz : ∀ j : Fin 2, ‖(![p.1, p.2] : Fin 2 → Plane) j‖ < ρ := by
      intro j
      fin_cases j
      · exact (hgsupp p.1 (fun h₁ => h (Or.inl h₁))).trans_lt hρ
      · exact (hgsupp p.2 (fun h₂ => h (Or.inr h₂))).trans_lt hρ
    have htest0 : tensorSquare g (X (y, p)) = 0 := by
      by_contra htest1
      apply hy
      exact fun j _ => centers_in_box e hz (tensorSquare_support_positions hgs htest1) j
    change f p.1 * f p.2 * (tensorSquare g (X (y, p)) * W (X (y, p)) / _) = 0
    rw [htest0, zero_mul, zero_div, mul_zero]
  simp only [hY, integral_zero]

end KPZ.ContactSquare
