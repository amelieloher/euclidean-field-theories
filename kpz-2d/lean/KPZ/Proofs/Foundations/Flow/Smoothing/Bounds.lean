module

public import KPZ.Defs.Heights
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import KPZ.Proofs.Common.Cell

/-!
# Oscillation and displacement for a positive kernel

These estimates use the integral representation in Section 8.2.
The contraction uses the common fraction of any two normalized kernel rows.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Smoothing

variable {l : ℝ≥0∞}

theorem integrable_on_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hl : 0 < l) (hlt : l < ⊤) (hf : Continuous f) :
    Integrable f (volume.restrict (cell l)) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (KPZ.cell_subset_ball hl hlt)

private theorem cell_mass (hl : 0 < l) (hlt : l < ⊤) :
    (volume.restrict (cell l)).real univ = l.toReal ^ 2 := by
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  have hbox : (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' cell l =
      Set.pi univ (fun _ : Fin 2 => Ioo (-(l.toReal / 2)) (l.toReal / 2)) := by
    ext x
    simp only [mem_preimage, cell, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ioo]
    refine forall_congr' fun i => ?_
    rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff hL, ENNReal.toReal_ofReal hL.le, ← abs_lt]
    constructor <;> intro hi <;> linarith only [hi]
  rw [Measure.real, Measure.restrict_apply_univ,
    ← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (KPZ.Maps.measurableSet_cell l).nullMeasurableSet, hbox, volume_pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show l.toReal / 2 - -(l.toReal / 2) = l.toReal by ring, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hL.le]

private theorem periodic_range (hl : 0 < l) (hlt : l < ⊤) {h : Height}
    (hp : IsPeriodic l h) : BddBelow (range h) ∧ BddAbove (range h) := by
  have hL := ENNReal.toReal_pos hl.ne' hlt.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
    h.continuous.continuousOn
  have hbound (x : Plane) : |h x| ≤ C := by
    have he := hp _ (WeightAux.torusRep_sub_mem l x) x
    rw [add_sub_cancel] at he
    rw [← he, ← Real.norm_eq_abs]
    apply hC
    rw [Metric.mem_closedBall, dist_zero_right]
    refine KPZ.norm_le_side hL fun i => ?_
    have hi := toIcoMod_mem_Ico hL (-(l.toReal / 2)) (x i)
    simp only [torusRep, hL, ↓reduceDIte, abs_le]
    exact ⟨hi.1, by linarith only [hi.2]⟩
  exact ⟨⟨-C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hbound x)).1⟩,
    ⟨C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hbound x)).2⟩⟩

private theorem osc_le_of_sub_le {f : Plane → ℝ} {D : ℝ}
    (h : ∀ x y, f x - f y ≤ D) : osc f ≤ D := by
  have ha : BddAbove (range f) := ⟨f 0 + D, by rintro _ ⟨x, rfl⟩; linarith [h x 0]⟩
  have hsup (y : Plane) := csSup_le (range_nonempty f)
    (show ∀ z ∈ range f, z ≤ f y + D by rintro _ ⟨x, rfl⟩; linarith [h x y])
  unfold osc
  apply sub_le_comm.mp
  exact le_csInf (range_nonempty f) (by rintro _ ⟨y, rfl⟩; linarith only [hsup y])

private theorem integral_exp_pos (hl : 0 < l) (hlt : l < ⊤) (h : Height) :
    0 < ∫ x in cell l, Real.exp (h x) := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (integrable_on_cell hl hlt (Real.continuous_exp.comp h.continuous))]
  rw [show Function.support (fun x => Real.exp (h x)) = univ by
    exact eq_univ_of_forall (fun x => (Real.exp_pos (h x)).ne')]
  have hm := cell_mass hl hlt
  rw [Measure.real] at hm
  exact lt_of_le_of_ne bot_le (by
    intro he
    rw [← he, ENNReal.toReal_zero] at hm
    exact (pow_pos (ENNReal.toReal_pos hl.ne' hlt.ne) 2).ne' hm.symm)

/-- Comparing the Cole–Hopf integral with constant multiples of its initial mass. -/
theorem kernel_integral_bounds (hl : 0 < l) (hlt : l < ⊤) {K : Plane × Plane → ℝ}
    (hK : Continuous K) {B : ℝ}
    (hlo : ∀ z, B⁻¹ ≤ K z) (hhi : ∀ z, K z ≤ B) (h : Height) (y : Plane) :
    let M := ∫ x in cell l, Real.exp (h x)
    0 < M ∧ B⁻¹ * M ≤ (∫ x in cell l, K (x, y) * Real.exp (h x)) ∧
      (∫ x in cell l, K (x, y) * Real.exp (h x)) ≤ B * M := by
  have hI := integrable_on_cell hl hlt (Real.continuous_exp.comp h.continuous)
  have hJ : Integrable (fun x => K (x, y) * Real.exp (h x)) (volume.restrict (cell l)) :=
    integrable_on_cell hl hlt ((hK.comp (continuous_id.prodMk continuous_const)).mul
      (Real.continuous_exp.comp h.continuous))
  dsimp only
  refine ⟨integral_exp_pos hl hlt h, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hI.const_mul _) hJ
      (fun x => mul_le_mul_of_nonneg_right (hlo _) (Real.exp_pos _).le)
  · rw [← integral_const_mul]
    exact integral_mono hJ (hI.const_mul _)
      (fun x => mul_le_mul_of_nonneg_right (hhi _) (Real.exp_pos _).le)

/-- Bounds for the oscillation and the full height displacement. -/
theorem kernel_height_bounds (hl : 0 < l) (hlt : l < ⊤) {K : Plane × Plane → ℝ}
    (hK : Continuous K) {B : ℝ} (hB : 1 ≤ B)
    (hlo : ∀ z, B⁻¹ ≤ K z) (hhi : ∀ z, K z ≤ B) {h H : Height} (hp : IsPeriodic l h)
    (hH : ∀ y, Real.exp (H y) = ∫ x in cell l, K (x, y) * Real.exp (h x)) :
    osc H ≤ 2 * Real.log B ∧
      ∀ x, |H x - h x| ≤ osc h + (|Real.log (l.toReal ^ 2)| + Real.log B) := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let M := ∫ x in cell l, Real.exp (h x)
  have hb (y : Plane) := kernel_integral_bounds hl hlt hK hlo hhi h y
  have hM : 0 < M := (hb 0).1
  have hBr (y : Plane) : Real.log M - Real.log B ≤ H y ∧ H y ≤ Real.log M + Real.log B := by
    have h₁ := Real.log_le_log (mul_pos (inv_pos.mpr hBp) hM) (hb y).2.1
    have h₂ := Real.log_le_log (Real.exp_pos (H y)) ((hH y).trans_le (hb y).2.2)
    rw [← hH y, Real.log_exp, Real.log_mul (inv_ne_zero hBp.ne') hM.ne', Real.log_inv] at h₁
    rw [Real.log_exp, Real.log_mul hBp.ne' hM.ne'] at h₂
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  refine ⟨osc_le_of_sub_le (fun x y => by linarith only [(hBr x).2, (hBr y).1]), ?_⟩
  obtain ⟨hbelow, habove⟩ := periodic_range hl hlt hp
  let a := sInf (range h)
  let b := sSup (range h)
  have ha (y : Plane) : a ≤ h y := csInf_le hbelow (mem_range_self y)
  have hbh (y : Plane) : h y ≤ b := le_csSup habove (mem_range_self y)
  let m := l.toReal ^ 2
  have hmp : 0 < m := pow_pos (ENNReal.toReal_pos hl.ne' hlt.ne) 2
  have hI := integrable_on_cell hl hlt (Real.continuous_exp.comp h.continuous)
  have hc (r : ℝ) : (∫ _ in cell l, r) = m * r := by
    rw [integral_const, cell_mass hl hlt, smul_eq_mul]
  have h₁ : m * Real.exp a ≤ M := by
    rw [← hc]
    exact integral_mono (integrable_on_cell hl hlt continuous_const) hI
      (fun y => Real.exp_le_exp.mpr (ha y))
  have h₂ : M ≤ m * Real.exp b := by
    rw [← hc]
    exact integral_mono hI (integrable_on_cell hl hlt continuous_const)
      (fun y => Real.exp_le_exp.mpr (hbh y))
  have h₃ := Real.log_le_log (mul_pos hmp (Real.exp_pos a)) h₁
  have h₄ := Real.log_le_log hM h₂
  rw [Real.log_mul hmp.ne' (Real.exp_pos _).ne', Real.log_exp] at h₃ h₄
  intro x
  change |H x - h x| ≤ b - a + (|Real.log m| + Real.log B)
  rw [abs_le]
  constructor
  · linarith only [h₃, (hBr x).1, hbh x, neg_abs_le (Real.log m)]
  · linarith only [h₄, (hBr x).2, ha x, le_abs_self (Real.log m)]

/-- Oscillation contracts by (1-B^{-4}) when the kernel is between (B^{-1}) and (B). -/
theorem kernel_height_contracts (hl : 0 < l) (hlt : l < ⊤) {K : Plane × Plane → ℝ}
    (hK : Continuous K) {B : ℝ} (hB : 1 ≤ B)
    (hlo : ∀ z, B⁻¹ ≤ K z) (hhi : ∀ z, K z ≤ B)
    {h h' H H' : Height} (hp : IsPeriodic l (↑(h - h') : Plane → ℝ))
    (hH : ∀ y, Real.exp (H y) = ∫ x in cell l, K (x, y) * Real.exp (h x))
    (hH' : ∀ y, Real.exp (H' y) = ∫ x in cell l, K (x, y) * Real.exp (h' x)) :
    osc (H - H') ≤ (1 - (B ^ 4)⁻¹) * osc (h - h') := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let μ : Measure Plane := volume.restrict (cell l)
  let ε : ℝ := (B ^ 4)⁻¹
  have hε : 0 ≤ ε := by positivity
  have hε' : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB)
  obtain ⟨hbelow, habove⟩ := periodic_range hl hlt (h := h - h') hp
  let a := sInf (range (⇑(h - h')))
  let b := sSup (range (⇑(h - h')))
  have ha (x : Plane) : a ≤ h x - h' x := csInf_le hbelow (mem_range_self x)
  have hb (x : Plane) : h x - h' x ≤ b := le_csSup habove (mem_range_self x)
  let w (y x : Plane) := (Real.exp (H' y))⁻¹ * (K (x, y) * Real.exp (h' x))
  let r (y x : Plane) := (Real.exp (H' y))⁻¹ * (K (x, y) * Real.exp (h x))
  have hw (y : Plane) : Integrable (w y) μ :=
    integrable_on_cell hl hlt (continuous_const.mul
      ((hK.comp (continuous_id.prodMk continuous_const)).mul
        (Real.continuous_exp.comp h'.continuous)))
  have hr (y : Plane) : Integrable (r y) μ :=
    integrable_on_cell hl hlt (continuous_const.mul
      ((hK.comp (continuous_id.prodMk continuous_const)).mul
        (Real.continuous_exp.comp h.continuous)))
  have hwint (y : Plane) : ∫ x, w y x ∂μ = 1 := by
    rw [show w y = fun x => _ by rfl, integral_const_mul, ← hH' y,
      inv_mul_cancel₀ (Real.exp_pos (H' y)).ne']
  have hrint (y : Plane) : ∫ x, r y x ∂μ = Real.exp (H y - H' y) := by
    rw [show r y = fun x => _ by rfl, integral_const_mul, ← hH y,
      Real.exp_sub, div_eq_mul_inv, mul_comm]
  have hwr (y x : Plane) : r y x = w y x * Real.exp (h x - h' x) := by
    rw [Real.exp_sub]
    dsimp only [w, r]
    field_simp [Real.exp_ne_zero]
  have hwpos (y x : Plane) : 0 ≤ w y x := by
    exact mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)
      (mul_nonneg ((inv_pos.mpr hBp).le.trans (hlo _)) (Real.exp_pos _).le)
  have hmix (y y' x : Plane) : ε * w y x ≤ w y' x := by
    let M := ∫ u in cell l, Real.exp (h' u)
    have h₁ := kernel_integral_bounds hl hlt hK hlo hhi h' y
    have h₂ := kernel_integral_bounds hl hlt hK hlo hhi h' y'
    have hlow : B⁻¹ * M ≤ Real.exp (H' y) := (h₁.2.1).trans_eq (hH' y).symm
    have hupp : Real.exp (H' y') ≤ B * M := (hH' y').trans_le h₂.2.2
    have hp₁ := mul_le_mul (hhi (x, y)) hupp (Real.exp_pos _).le hBp.le
    have hp₂ := mul_le_mul (hlo (x, y')) hlow
      (mul_nonneg (inv_nonneg.mpr hBp.le) h₁.1.le) ((inv_pos.mpr hBp).le.trans (hlo _))
    dsimp only [w, ε]
    have hcross : K (x, y) * Real.exp (H' y') ≤ B ^ 4 * (K (x, y') * Real.exp (H' y)) := by
      calc
        _ ≤ B * (B * M) := hp₁
        _ = B ^ 4 * (B⁻¹ * (B⁻¹ * M)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hp₂ (by positivity)
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← div_eq_inv_mul]
    apply (div_le_iff₀ (pow_pos hBp 4)).mpr
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [show ((K (x, y') * Real.exp (h' x)) / Real.exp (H' y')) * B ^ 4 *
      Real.exp (H' y) = (B ^ 4 * (K (x, y') * Real.exp (H' y)) * Real.exp (h' x)) /
        Real.exp (H' y') by ring]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    convert mul_le_mul_of_nonneg_right hcross (Real.exp_pos (h' x)).le using 1; ring
  apply osc_le_of_sub_le
  intro y y'
  let Δ := H y - H' y
  let Δ' := H y' - H' y'
  have hupper : Real.exp Δ ≤ Real.exp b := by
    have h := integral_mono (hr y) ((hw y).mul_const (Real.exp b)) (fun x => by
      rw [hwr]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb x)) (hwpos y x))
    rwa [hrint, integral_mul_const, hwint, one_mul] at h
  have hres : ∀ x, (w y' x - ε * w y x) * Real.exp a ≤ r y' x - ε * r y x := by
    intro x
    rw [hwr y', hwr y]
    rw [show w y' x * Real.exp (h x - h' x) - ε * (w y x * Real.exp (h x - h' x)) =
      (w y' x - ε * w y x) * Real.exp (h x - h' x) by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ha x)) (sub_nonneg.mpr (hmix y y' x))
  have h := integral_mono (((hw y').sub ((hw y).const_mul ε)).mul_const (Real.exp a))
    ((hr y').sub ((hr y).const_mul ε)) hres
  simp only [Pi.sub_apply] at h
  rw [integral_mul_const, integral_sub (hw y') ((hw y).const_mul ε),
    integral_sub (hr y') ((hr y).const_mul ε), hwint y', hrint y',
    integral_const_mul ε (w y), integral_const_mul ε (r y), hwint y, hrint y, mul_one] at h
  change (1 - ε) * Real.exp a ≤ Real.exp Δ' - ε * Real.exp Δ at h
  have hex : Real.exp (Δ - (1 - ε) * (b - a)) ≤
      ε * Real.exp Δ + (1 - ε) * Real.exp a := by
    have h₁ := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (a - b)) hε
      (sub_nonneg.mpr hε') (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      Real.exp_zero, mul_one, Real.exp_sub] at h₁
    rw [show Δ - (1 - ε) * (b - a) = Δ + (1 - ε) * (a - b) by ring, Real.exp_add]
    calc
      _ ≤ Real.exp Δ * (ε + (1 - ε) * (Real.exp a / Real.exp b)) :=
        mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
      _ ≤ _ := by
        have h₂ : Real.exp Δ / Real.exp b ≤ 1 :=
          (div_le_iff₀ (Real.exp_pos b)).2 (by simpa only [one_mul] using hupper)
        have h₃ := mul_le_mul_of_nonneg_left h₂
          (mul_nonneg (sub_nonneg.mpr hε') (Real.exp_pos a).le)
        calc
          _ = ε * Real.exp Δ + ((1 - ε) * Real.exp a) * (Real.exp Δ / Real.exp b) := by ring
          _ ≤ ε * Real.exp Δ + ((1 - ε) * Real.exp a) * 1 := add_le_add_right h₃ _
          _ = _ := by ring
  change Δ - Δ' ≤ (1 - ε) * (b - a)
  have hstep : ε * Real.exp Δ + (1 - ε) * Real.exp a ≤ Real.exp Δ' := by
    linarith only [h]
  have hfinal := Real.exp_le_exp.mp (hex.trans hstep)
  linarith only [hfinal]

end KPZ.Foundations.Smoothing
