module

public import Phi44Eps.Statements.S10.FixedPoint
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Centred lattice cubes for the midpoint estimate at paper line 3423. -/

public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ZeroSourceForm

noncomputable def gridCell (R : ℝ) (x : Site) : Set Space :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun k : Fin 3 =>
    Ico ((scaledSite R x) k - (2 * R)⁻¹) ((scaledSite R x) k + (2 * R)⁻¹))

private noncomputable def closedCell (R : ℝ) (x : Site) : Set Space :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun k : Fin 3 =>
    Icc ((scaledSite R x) k - (2 * R)⁻¹) ((scaledSite R x) k + (2 * R)⁻¹))

theorem gridCell_measurable (R : ℝ) (x : Site) : MeasurableSet (gridCell R x) :=
  (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico).preimage (PiLp.volume_preserving_ofLp _).measurable

private theorem gridCell_ae_eq (R : ℝ) (x : Site) :
    gridCell R x =ᵐ[(volume : Measure Space)] closedCell R x := by
  have h : (Set.univ.pi fun k : Fin 3 => Ico ((scaledSite R x) k - (2 * R)⁻¹) ((scaledSite R x) k + (2 * R)⁻¹)) =ᵐ[(volume : Measure (Fin 3 → ℝ))]
    (Set.univ.pi fun k : Fin 3 => Icc ((scaledSite R x) k - (2 * R)⁻¹) ((scaledSite R x) k + (2 * R)⁻¹)) := Measure.pi_Ico_ae_eq_pi_Icc
  exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae_eq_comp h

theorem gridCell_volume {R : ℝ} (hR : 0 < R) (x : Site) :
    volume (gridCell R x) = ENNReal.ofReal (R ^ (-3 : ℝ)) := by
  rw [gridCell, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  have hi (k : Fin 3) : (scaledSite R x) k + (2 * R)⁻¹ -
      ((scaledSite R x) k - (2 * R)⁻¹) = R⁻¹ := by field_simp; ring
  rw [MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, hi, prod_const, card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le)]
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]
  
theorem gridCell_disjoint {R : ℝ} (hR : 0 < R) :
    Pairwise (fun x y => Disjoint (gridCell R x) (gridCell R y)) := by
  intro x y hxy
  refine Set.disjoint_left.mpr fun z hx hy => hxy (funext fun k => ?_)
  have hxk := hx k trivial
  have hyk := hy k trivial
  change R⁻¹ * (x k : ℝ) - (2 * R)⁻¹ ≤ z k ∧
    z k < R⁻¹ * (x k : ℝ) + (2 * R)⁻¹ at hxk
  change R⁻¹ * (y k : ℝ) - (2 * R)⁻¹ ≤ z k ∧
    z k < R⁻¹ * (y k : ℝ) + (2 * R)⁻¹ at hyk
  have hh : (2 * R)⁻¹ = R⁻¹ / 2 := by field_simp
  rw [hh] at hxk hyk
  have h1 : (x k : ℝ) - (y k : ℝ) < 1 := by
    have := (mul_lt_mul_iff_right₀ (inv_pos.mpr hR)).mp
      (show R⁻¹ * ((x k : ℝ) - (y k : ℝ)) < R⁻¹ * 1 by linarith [hxk.1, hyk.2])
    exact this
  have h2 : (y k : ℝ) - (x k : ℝ) < 1 := by
    exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hR)).mp
      (show R⁻¹ * ((y k : ℝ) - (x k : ℝ)) < R⁻¹ * 1 by linarith [hyk.1, hxk.2])
  have h1' : x k - y k < 1 := by exact_mod_cast h1
  have h2' : y k - x k < 1 := by exact_mod_cast h2
  omega

theorem gridCell_cover {R : ℝ} (hR : 0 < R) : ⋃ x : Site, gridCell R x = univ := by
  refine eq_univ_of_forall fun z => ?_
  let x : Site := fun k => ⌊R * z k + 1 / 2⌋
  refine mem_iUnion.mpr ⟨x, ?_⟩
  intro k _
  change R⁻¹ * (x k : ℝ) - (2 * R)⁻¹ ≤ z k ∧ z k < R⁻¹ * (x k : ℝ) + (2 * R)⁻¹
  have hh : (2 * R)⁻¹ = R⁻¹ / 2 := by field_simp
  rw [hh]
  have h1 := Int.floor_le (R * z k + 1 / 2)
  have h2 := Int.lt_floor_add_one (R * z k + 1 / 2)
  change (x k : ℝ) ≤ _ at h1
  change _ < (x k : ℝ) + 1 at h2
  constructor
  · have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul] at this
    linarith
  · have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hR)
    rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul, mul_one] at this
    linarith

private theorem closedCell_dist {R : ℝ} (hR : 0 < R) (x : Site) {z : Space}
    (hz : z ∈ closedCell R x) : ‖z - scaledSite R x‖ ≤ 2 / R := by
  have hcoord (k : Fin 3) : ‖(z - scaledSite R x) k‖ ≤ R⁻¹ := by
    have hk := hz k trivial
    change (scaledSite R x) k - (2 * R)⁻¹ ≤ z k ∧ z k ≤ (scaledSite R x) k + (2 * R)⁻¹ at hk
    have hh : (2 * R)⁻¹ = R⁻¹ / 2 := by field_simp
    rw [hh] at hk
    have hp := inv_pos.mpr hR
    change |z k - (scaledSite R x) k| ≤ R⁻¹
    exact abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hs : ‖z - scaledSite R x‖ ^ 2 ≤ 3 * (R⁻¹)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _k : Fin 3, (R⁻¹)^2 := sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hcoord k) 2
      _ = _ := by simp
  rw [div_eq_mul_inv]
  nlinarith [norm_nonneg (z - scaledSite R x), inv_pos.mpr hR]

theorem gridCell_dist {R : ℝ} (hR : 0 < R) (x : Site) {z : Space}
    (hz : z ∈ gridCell R x) : ‖z - scaledSite R x‖ ≤ 2 / R :=
  closedCell_dist hR x (fun k hk => ⟨(hz k hk).1, (hz k hk).2.le⟩)

private theorem closedCell_reflect (R : ℝ) (x : Site) (z : Space) :
    scaledSite R x + (scaledSite R x - z) ∈ closedCell R x ↔ z ∈ closedCell R x := by
  constructor <;> intro h k hk
  all_goals
    have hv := h k hk
    change _ ≤ _ ∧ _ ≤ _ at hv ⊢
    simp only [PiLp.add_apply, PiLp.sub_apply] at hv ⊢
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩

/-- A centred cube has the same integral after reflection about its centre. -/
theorem gridCell_integral_reflect (R : ℝ) (x : Site) (f : Space → ℝ) :
    (∫ z in gridCell R x, f (scaledSite R x + (scaledSite R x - z))) =
      ∫ z in gridCell R x, f z := by
  rw [setIntegral_congr_set (gridCell_ae_eq R x), setIntegral_congr_set (gridCell_ae_eq R x)]
  let c := scaledSite R x
  let e : Space ≃ᵐ Space := (MeasurableEquiv.neg Space).trans (MeasurableEquiv.addLeft (c + c))
  have he : ∀ z, e z = c + (c - z) := fun z => by change c + c + -z = _; abel
  have hp : MeasurePreserving e volume volume := by
    exact (Measure.measurePreserving_neg volume).trans (measurePreserving_add_left volume (c+c))
  have hpre : e ⁻¹' closedCell R x = closedCell R x := by
    ext z
    change e z ∈ closedCell R x ↔ _
    rw [he]
    exact closedCell_reflect R x z
  have hm : MeasurableSet (closedCell R x) :=
    (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Icc).preimage (PiLp.volume_preserving_ofLp _).measurable
  have hp' : MeasurePreserving e (volume.restrict (closedCell R x)) (volume.restrict (closedCell R x)) := by
    simpa only [hpre] using hp.restrict_preimage hm
  change (∫ z in closedCell R x, f (c + (c - z))) = _
  simp_rw [← he]
  exact hp'.integral_comp' f

end Phi44Eps.Proofs.ZeroSourceForm
