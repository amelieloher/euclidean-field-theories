module

public import Phi44.Proofs.P1.Couple.SpectralQuotient
import Mathlib.MeasureTheory.Group.Measure

/-! Reflection symmetry of the spectral densities used at paper line 3356. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Set
open scoped ENNReal

/-- Reflection preserves the restricted Lebesgue measure on the Brillouin zone. -/
public theorem coupling_brillouin_neg :
    MeasurePreserving (Neg.neg : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (volume.restrict brillouinZone) (volume.restrict brillouinZone) := by
  let e := MeasurableEquiv.neg (Fin 4 → ℝ)
  have he : e ⁻¹' brillouinZone = brillouinZone := by
    ext p
    have hh {q : Fin 4 → ℝ} (h : q ∈ brillouinZone) : -q ∈ brillouinZone :=
      ⟨fun i => neg_le_neg (h.2 i), fun i => by
        change -q i ≤ Real.pi
        simpa only [neg_neg] using neg_le_neg (h.1 i)⟩
    change -p ∈ brillouinZone ↔ p ∈ brillouinZone
    exact ⟨fun h => by simpa only [neg_neg] using hh h, hh⟩
  refine ⟨e.measurable, ?_⟩
  change (volume.restrict brillouinZone).map e = volume.restrict brillouinZone
  rw [← he]
  conv_lhs =>
    rw [← Measure.restrict_map e.measurable
      (show MeasurableSet brillouinZone from isClosed_Icc.measurableSet),
      show volume.map e = volume from Measure.map_neg_eq_self volume]
  rw [he]

private theorem quotient_neg (p : Fin 4 → ℝ) :
    covariance_momentumQuotient (-p) = -covariance_momentumQuotient p := by
  funext i
  simp only [covariance_momentumQuotient, Pi.neg_apply, neg_div, AddCircle.coe_neg]

/-- Haar measure on the momentum torus is preserved by reflection. -/
public theorem coupling_torus_preserving_neg :
    MeasurePreserving (Neg.neg : UnitAddTorus (Fin 4) → UnitAddTorus (Fin 4)) volume volume := by
  have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have : ∀ _i : Fin 4, SigmaFinite (volume : Measure UnitAddCircle) := by
    intro i
    rw [hc]
    infer_instance
  have hm := measurePreserving_pi
    (α := fun _ : Fin 4 => UnitAddCircle) (β := fun _ => UnitAddCircle)
    (fun _ => (volume : Measure UnitAddCircle)) (fun _ => (volume : Measure UnitAddCircle))
    (fun _ => Measure.measurePreserving_neg (volume : Measure UnitAddCircle))
  have hv : (volume : Measure (UnitAddTorus (Fin 4))) =
      Measure.pi (fun _ : Fin 4 => (volume : Measure UnitAddCircle)) := by
    exact volume_pi
  exact ⟨measurable_neg, by
    rw [hv]
    exact hm.map_eq⟩

/-- Symmetrization on the torus pulls back to symmetrization in centered
momenta, including for versions defined only almost everywhere. -/
public theorem coupling_exists_even_density {G : (Fin 4 → ℝ) → ℝ}
    (hG : IntegrableOn G brillouinZone) :
    ∃ H : UnitAddTorus (Fin 4) → ℝ, Measurable H ∧ Integrable H ∧
      (∀ q, H (-q) = H q) ∧
      (∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = (G p + G (-p)) / 2) := by
  obtain ⟨H, hm, hi, he⟩ := covariance_exists_torus_density hG
  let F (p : UnitAddTorus (Fin 4)) := (H p + H (-p)) / 2
  have hn : MeasurePreserving (Neg.neg : UnitAddTorus (Fin 4) → UnitAddTorus (Fin 4)) volume volume :=
    coupling_torus_preserving_neg
  have hI : Integrable (fun p => H (-p)) := hn.integrable_comp_of_integrable hi
  refine ⟨F, (hm.add (hm.comp measurable_neg)).div_const _,
    (hi.add hI).div_const _, fun p => ?_, ?_⟩
  · simp only [F, neg_neg, add_comm]
  · filter_upwards [he, coupling_brillouin_neg.quasiMeasurePreserving.tendsto_ae.eventually he]
      with p hp hn
    simp only [F, ← quotient_neg, hp, hn]

/-- If two values satisfy the same squared-error bound after taking square
roots, so does their arithmetic mean before taking the square root. -/
public theorem coupling_average_sqrt_cost {a b c L : ℝ}
    (h₁ : (√a - c) ^ 2 ≤ L) (h₂ : (√b - c) ^ 2 ≤ L) :
    (√((a + b) / 2) - c) ^ 2 ≤ L := by
  have hL : 0 ≤ L := (sq_nonneg _).trans h₁
  have hh (x : ℝ) (h : x ^ 2 ≤ L) : |x| ≤ √L := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have h₁' := abs_le.mp (hh _ h₁)
  have h₂' := abs_le.mp (hh _ h₂)
  rw [← sq_abs, ← Real.sq_sqrt hL]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  apply abs_le.mpr
  rcases le_total a b with h | h
  · have hlo := Real.sqrt_le_sqrt (show a ≤ (a + b) / 2 by linarith only [h])
    have hhi := Real.sqrt_le_sqrt (show (a + b) / 2 ≤ b by linarith only [h])
    exact ⟨h₁'.1.trans (sub_le_sub_right hlo c), (sub_le_sub_right hhi c).trans h₂'.2⟩
  · have hlo := Real.sqrt_le_sqrt (show b ≤ (a + b) / 2 by linarith only [h])
    have hhi := Real.sqrt_le_sqrt (show (a + b) / 2 ≤ a by linarith only [h])
    exact ⟨h₂'.1.trans (sub_le_sub_right hlo c), (sub_le_sub_right hhi c).trans h₁'.2⟩

end Phi44.Proofs
