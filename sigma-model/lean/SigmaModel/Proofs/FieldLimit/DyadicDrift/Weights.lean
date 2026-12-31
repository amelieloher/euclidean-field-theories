module

public import SigmaModel.Proofs.FieldLimit.Weights.Weights
public import SigmaModel.Proofs.FieldLimit.Coupling.ProfileMap

/-! The planar weight budgets and support used in L7981–L7999. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

/-- The radius estimate includes the end case of a mesh with one cell per unit. -/
theorem weight_radius {f : E2 → ℝ} {m : ℝ} (hm : 1 ≤ m)
    (hf : ∀ x, 2 * m < ‖x‖ → f x = 0) {z : Lattice} (hz : fieldWeight m⁻¹ f z ≠ 0) :
    Bg.latticeRadius z ≤ 4 * m ^ 2 := by
  have hx : ∃ x ∈ Bg.gridCell 0 m⁻¹ z, f x ≠ 0 := by
    by_contra! h
    apply hz
    unfold fieldWeight Bg.cellMass
    rw [setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _) (g := fun _ => 0) h]
    simp
  obtain ⟨x, hx, hfx⟩ := hx
  have hxnorm : ‖x‖ ≤ 2 * m := le_of_not_gt fun h => hfx (hf x h)
  let v : E2 := WithLp.toLp 2 fun i => (z i : ℝ)
  have hcoord (i : Fin 2) : |(v - m • x) i| ≤ 1 := by
    have he := (Bg.Cell.mem_gridCell_iff 0 x (inv_pos.mpr (by linarith)) z).mp hx i
    simp only [PiLp.zero_apply, sub_zero, div_inv_eq_mul] at he
    have h1 := Int.floor_le (x i * m)
    have h2 := Int.lt_floor_add_one (x i * m)
    rw [he] at h1 h2
    simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hn : ‖v - m • x‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_nonneg |(v - m • x) 0|, sq_nonneg |(v - m • x) 1|,
      pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2,
      pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2]
  calc
    Bg.latticeRadius z = ‖v‖ := rfl
    _ ≤ ‖v - m • x‖ + ‖m • x‖ := by simpa using norm_add_le (v - m • x) (m • x)
    _ ≤ 2 + m * (2 * m) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ m)]
      gcongr
    _ ≤ 4 * m ^ 2 := by nlinarith

theorem weight_budgets (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) :
    ∃ C > (0 : ℝ), ∀ (m : ℝ), 1 ≤ m →
    ∀ f : E2 → ℝ, ContDiff ℝ 1 f → fieldJet 1 f < ⊤ →
      ∃ w : Lattice →₀ ℝ, (w : Lattice → ℝ) = fieldWeight m⁻¹ (fieldLocalize ζ h m f) ∧
        (∀ z ∈ w.support, Bg.latticeRadius z ≤ 4 * m ^ 2) ∧
        (∑ z ∈ w.support, |w z|) ≤ C * (fieldJet 1 f).toReal ∧
        Real.sqrt (∑ z ∈ w.support, w z ^ 2) ≤ C * (fieldJet 1 f).toReal / m ∧
        ∀ v, (∑' z, |w z - w (z+v)|) ≤ (C * (fieldJet 1 f).toReal / m) * Bg.latticeRadius v := by
  classical
  obtain ⟨C,hC,hweights⟩ := FieldWeights.proof ζ h hζ hh
  obtain ⟨D,hD,hloc⟩ := FieldLocalization.proof ζ h hζ hh 1
  let I := ∫ x : E2, ((1 + ‖x‖)^8)⁻¹
  have hI : 0 ≤ I := integral_nonneg (fun _ => by positivity)
  refine ⟨C + D * I, by positivity, ?_⟩
  intro m hm f hf hj
  let g := fieldLocalize ζ h m f
  obtain ⟨hs,_,hb⟩ := hweights m hm f hf hj
  let w := Finsupp.ofSupportFinite (fieldWeight m⁻¹ g) hs
  have hw : (w : Lattice → ℝ) = fieldWeight m⁻¹ g := Finsupp.ofSupportFinite_coe
  obtain ⟨_, hi, hg, hsup, _, _, hjet, _⟩ := hloc m hm f hf hj
  have hnorm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne) hjet
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at hnorm
  have hfin := hjet.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne).lt_top
  have hv := fieldDecay_integral_bound (hg.continuous_fderiv one_ne_zero)
    (fun x => by simpa only [norm_iteratedFDeriv_one] using fieldJet_pointwise le_rfl hfin x)
  have hsum : (∑' z, |w z|) + m * Real.sqrt (∑' z, w z^2) ≤
      C * (fieldJet 1 f).toReal := by
    have hbb := (Finset.single_le_sum (f := fun i : Fin 2 => (∑' z, |w z|) +
      m * Real.sqrt (∑' z, w z^2) +
      m * (∑' z, |w (z + Bg.latticeStep i) - w z|) +
      m^2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z)^2))
      (fun _ _ => by positivity) (Finset.mem_univ (0 : Fin 2))).trans
      (by simpa only [hw] using hb)
    have h₁ : 0 ≤ ∑' z : Lattice, |w (z + Bg.latticeStep 0) - w z| :=
      tsum_nonneg fun _ => abs_nonneg _
    linarith [mul_nonneg (show 0 ≤ m by linarith) h₁,
      mul_nonneg (sq_nonneg m) (Real.sqrt_nonneg
        (∑' z : Lattice, (w (z + Bg.latticeStep 0) - w z)^2))]
  have hm' : 0 < m := by linarith
  refine ⟨w, hw, fun z hz => weight_radius hm hsup (by
    rw [← hw]; exact Finsupp.mem_support_iff.mp hz), ?_, ?_, ?_⟩
  · have he : (∑' z, |w z|) = ∑ z ∈ w.support, |w z| :=
      tsum_eq_sum (fun z hz => by rw [Finsupp.notMem_support_iff.mp hz, abs_zero])
    rw [← he]
    linarith [mul_nonneg (mul_nonneg hD.le hI) (ENNReal.toReal_nonneg (a := fieldJet 1 f)),
      mul_nonneg hm'.le (Real.sqrt_nonneg (∑' z : Lattice, w z ^ 2))]
  · have he : (∑' z, w z^2) = ∑ z ∈ w.support, w z^2 :=
      tsum_eq_sum (fun z hz => by
        rw [Finsupp.notMem_support_iff.mp hz, zero_pow (by decide : 2 ≠ 0)])
    rw [← he, le_div_iff₀ hm']
    have h₁ : 0 ≤ ∑' z : Lattice, |w z| := tsum_nonneg fun _ => abs_nonneg _
    linarith [mul_nonneg (mul_nonneg hD.le hI) (ENNReal.toReal_nonneg (a := fieldJet 1 f)), h₁]
  · intro v
    let a : E2 := m⁻¹ • WithLp.toLp 2 fun j => (v j : ℝ)
    let d := fun x => g (x+a) - g x
    have hd : Integrable d := (hi.comp_add_right a).sub hi
    have he (z : Lattice) : w (z+v) - w z = Bg.cellMass d 0 m⁻¹ z := by
      rw [show w (z+v) = fieldWeight m⁻¹ g (z+v) from congrFun hw _,
        show w z = fieldWeight m⁻¹ g z from congrFun hw _, fieldWeight, fieldWeight]
      exact Bg.Cell.cellMass_difference hi 0 m⁻¹ z v
    have hnorma : ‖a‖ = m⁻¹ * Bg.latticeRadius v := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm'.le)]
      rfl
    simp_rw [abs_sub_comm (w _) (w (_+v)), he]
    calc
      _ ≤ ∫ x, |d x| := Bg.Cell.cellMass_tsum_abs_le hd 0 (inv_pos.mpr hm')
      _ ≤ (∫ x, ‖fderiv ℝ g x‖) * ‖a‖ :=
        (Bg.SmoothTranslationVariation.proof g hg).1 hv.1 a
      _ ≤ ((D * I) * (fieldJet 1 f).toReal) * (m⁻¹ * Bg.latticeRadius v) := by
        rw [hnorma]
        have hh' := hv.2.trans (mul_le_mul_of_nonneg_right hnorm hI)
        apply mul_le_mul_of_nonneg_right (hh'.trans_eq (by ring)) (by
          exact mul_nonneg (inv_nonneg.mpr hm'.le) (norm_nonneg _))
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_assoc ((C + D * I) * (fieldJet 1 f).toReal)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC.le) ENNReal.toReal_nonneg)
          (mul_nonneg (inv_nonneg.mpr hm'.le) (norm_nonneg _))

end SigmaModel.FieldDyadicDrift

