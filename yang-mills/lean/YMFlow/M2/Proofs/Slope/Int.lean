module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Real.Pi.Bounds
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import YMFlow.Lib.Torus.PJ2

/-!
# l.slope, helper: the integrals of the model (11:443-451)

In polar coordinates (copied from M3 `Proofs/TableIntegral.lean`) `∫⟨k⟩⁻⁶ = π²/(2η²)`, `∫(k₁²+k₂²)⟨k⟩⁻⁸ = π²/(6η²)`,
`∫⟨k⟩⁻⁵ = 4π²/(3η)` over `ℝ⁴`; the radial primitives are polynomials in `q = ⟨r⟩⁻¹`. A function on the box which differs from the model
`Md` by `O(⟨k⟩⁻⁵)` has the integral `(2π)⁴κ/(4η²) + O(η⁻¹)` (`slope_integral`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YMFlow.M2.Proofs.Slope

open YMFlow

/-! ## Radial integrals -/

variable {η : ℝ}

theorem radial6 (h : 0 < η) : IntegrableOn (fun r => r ^ 3 * Lib.Torus.qr η r ^ 6) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r ^ 3 * Lib.Torus.qr η r ^ 6 = 1 / (4 * η ^ 2) := by
  have := Lib.Torus.radial_aux h (fun q => (1 - η ^ 2 * q ^ 2) ^ 2 / (4 * η ^ 2)) (fun q => -(q * (1 - η ^ 2 * q ^ 2))) 6
    (fun q => by
      have h1 := ((((hasDerivAt_id q).pow 2).const_mul (η ^ 2)).const_sub 1).pow 2
      refine (h1.div_const (4 * η ^ 2)).congr_deriv ?_
      simp only [id]
      field_simp
      norm_num
      ring)
    (fun r => by
      have e := Lib.Torus.qr_rel h r
      have e' : 1 - η ^ 2 * Lib.Torus.qr η r ^ 2 = r ^ 2 * Lib.Torus.qr η r ^ 2 := by linear_combination -e
      rw [e']; ring)
  refine ⟨this.1, this.2.trans ?_⟩
  have := h.ne'
  field_simp
  ring

theorem radial8 (h : 0 < η) : IntegrableOn (fun r => r ^ 3 * Lib.Torus.qr η r ^ 8) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r ^ 3 * Lib.Torus.qr η r ^ 8 = 1 / (12 * η ^ 4) := by
  have := Lib.Torus.radial_aux h (fun q => (1 - η ^ 2 * q ^ 2) ^ 2 * (1 + 2 * (η ^ 2 * q ^ 2)) / (12 * η ^ 4))
    (fun q => -(q ^ 3 * (1 - η ^ 2 * q ^ 2))) 8
    (fun q => by
      have h0 := ((hasDerivAt_id q).pow 2).const_mul (η ^ 2)
      have h1 := ((h0.const_sub 1).pow 2).mul ((h0.const_mul 2).const_add 1)
      refine (h1.div_const (12 * η ^ 4)).congr_deriv ?_
      simp only [id, Pi.pow_apply]
      field_simp
      norm_num
      ring)
    (fun r => by
      have e := Lib.Torus.qr_rel h r
      have e' : 1 - η ^ 2 * Lib.Torus.qr η r ^ 2 = r ^ 2 * Lib.Torus.qr η r ^ 2 := by linear_combination -e
      rw [e']; ring)
  refine ⟨this.1, this.2.trans ?_⟩
  have := h.ne'
  field_simp
  ring

/-! ## Polar coordinates (copied from M3 `Proofs/TableIntegral.lean`) -/

theorem int6 (h : 0 < η) : Integrable (fun k => Lib.Torus.jq η k ^ 6) ∧ ∫ k, Lib.Torus.jq η k ^ 6 = Real.pi ^ 2 / (2 * η ^ 2) := by
  simp only [Lib.Torus.jq_eq]
  refine ⟨Lib.Torus.integrable_radial (g := fun r => Lib.Torus.qr η r ^ 6) (radial6 h).1, ?_⟩
  rw [Lib.Torus.integral_radial fun r => Lib.Torus.qr η r ^ 6, (radial6 h).2]
  have := h.ne'
  field_simp
  norm_num

theorem int8 (h : 0 < η) : Integrable (fun k => Lib.Torus.jq η k ^ 8) ∧ ∫ k, Lib.Torus.jq η k ^ 8 = Real.pi ^ 2 / (6 * η ^ 4) := by
  simp only [Lib.Torus.jq_eq]
  refine ⟨Lib.Torus.integrable_radial (g := fun r => Lib.Torus.qr η r ^ 8) (radial8 h).1, ?_⟩
  rw [Lib.Torus.integral_radial fun r => Lib.Torus.qr η r ^ 8, (radial8 h).2]
  have := h.ne'
  field_simp
  norm_num

/-! ## The symmetry `k₁₂² ↦ |k|²/2` -/

/-- The exchange of the coordinates `(0,1)` and `(2,3)`. -/
def swp (x : Dir → ℝ) : Dir → ℝ := fun i => x (i + 2)

theorem swp_preserving : MeasurePreserving swp :=
  (volume_measurePreserving_piCongrLeft (fun _ : Dir => ℝ) (Equiv.addRight (2 : Dir))).symm

theorem jq_swp (k : Dir → ℝ) : Lib.Torus.jq η (swp k) = Lib.Torus.jq η k := by
  simp only [Lib.Torus.jq, Lib.Torus.jw, Fin.sum_univ_four, swp]
  congr 3
  change k 2 ^ 2 + k 3 ^ 2 + k 0 ^ 2 + k 1 ^ 2 = _
  ring

theorem swp12 (k : Dir → ℝ) : swp k 0 ^ 2 + swp k 1 ^ 2 = k 2 ^ 2 + k 3 ^ 2 := rfl

theorem measurable_jq : Measurable (Lib.Torus.jq η) := by
  unfold Lib.Torus.jq Lib.Torus.jw
  fun_prop

theorem k12_le (h : 0 < η) (k : Dir → ℝ) : (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8 ≤ Lib.Torus.jq η k ^ 6 := by
  have e := Lib.Torus.jq_rel h k
  have hq := Lib.Torus.jq_pos h k
  have h1 : (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 2 ≤ 1 := by
    rw [← e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Fin.sum_univ_four]
    nlinarith [sq_nonneg (k 2), sq_nonneg (k 3), sq_nonneg η]
  calc (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8 = ((k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 2) * Lib.Torus.jq η k ^ 6 := by ring
    _ ≤ 1 * Lib.Torus.jq η k ^ 6 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

theorem int_k12 (h : 0 < η) : Integrable (fun k : Dir → ℝ => (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8) ∧
    ∫ k : Dir → ℝ, (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8 = Real.pi ^ 2 / (6 * η ^ 2) := by
  have hi : Integrable (fun k : Dir → ℝ => (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8) := by
    refine (int6 h).1.mono' ?_ (Eventually.of_forall fun k => ?_)
    · have := measurable_jq (η := η)
      exact (by fun_prop : Measurable fun k : Dir → ℝ => (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8).aestronglyMeasurable
    · have hq := Lib.Torus.jq_pos h k
      rw [Real.norm_of_nonneg (by positivity)]
      exact k12_le h k
  refine ⟨hi, ?_⟩
  have hi' : Integrable (fun k : Dir → ℝ => (k 2 ^ 2 + k 3 ^ 2) * Lib.Torus.jq η k ^ 8) := by
    have := swp_preserving.integrable_comp_of_integrable hi
    simpa only [Function.comp_def, jq_swp, swp12] using this
  have he : ∫ k : Dir → ℝ, (k 2 ^ 2 + k 3 ^ 2) * Lib.Torus.jq η k ^ 8 = ∫ k : Dir → ℝ, (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8 := by
    have := integral_map swp_preserving.measurable.aemeasurable
      (by rw [swp_preserving.map_eq]; exact hi.aestronglyMeasurable)
    rw [swp_preserving.map_eq] at this
    simpa only [jq_swp, swp12] using this.symm
  have hs : (∫ k : Dir → ℝ, (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8) + ∫ k : Dir → ℝ, (k 2 ^ 2 + k 3 ^ 2) * Lib.Torus.jq η k ^ 8 =
      (∫ k, Lib.Torus.jq η k ^ 6) - η ^ 2 * ∫ k, Lib.Torus.jq η k ^ 8 := by
    rw [← integral_add hi hi', ← integral_const_mul, ← integral_sub (int6 h).1 ((int8 h).1.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have e := Lib.Torus.jq_rel h k
    rw [Fin.sum_univ_four] at e
    beta_reduce
    linear_combination (Lib.Torus.jq η k ^ 6) * e
  rw [he, (int6 h).2, (int8 h).2] at hs
  have := h.ne'
  field_simp at hs ⊢
  linarith

/-! ## The model -/

/-- `½ tr 𝒪°_2 - tr 𝒪'°_2` (11:445). -/
def Md (N : ℕ) (η : ℝ) (k : Dir → ℝ) : ℝ :=
  8 * (N : ℝ) ^ 2 * Lib.Torus.jq η k ^ 6 - 2 * (N : ℝ) ^ 2 * (Lib.Torus.jq η k ^ 6 - 2 * ((k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8))

theorem integrable_Md (N : ℕ) (h : 0 < η) : Integrable (Md N η) :=
  ((int6 h).1.const_mul _).sub (((int6 h).1.sub ((int_k12 h).1.const_mul 2)).const_mul _)

theorem integral_Md (N : ℕ) (h : 0 < η) :
    4 * η ^ 2 * (((2 * Real.pi) ^ 4)⁻¹ * ∫ k, Md N η k) = kappa N := by
  have e : ∫ k, Md N η k = 8 * (N : ℝ) ^ 2 * (Real.pi ^ 2 / (2 * η ^ 2)) -
      2 * (N : ℝ) ^ 2 * (Real.pi ^ 2 / (2 * η ^ 2) - 2 * (Real.pi ^ 2 / (6 * η ^ 2))) := by
    have i2 : Integrable fun k : Dir → ℝ => Lib.Torus.jq η k ^ 6 - 2 * ((k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8) :=
      (int6 h).1.sub ((int_k12 h).1.const_mul 2)
    unfold Md
    rw [integral_sub ((int6 h).1.const_mul _) (i2.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub (int6 h).1 ((int_k12 h).1.const_mul 2),
      integral_const_mul, (int6 h).2, (int_k12 h).2]
  rw [e, kappa]
  have := h.ne'
  have := Real.pi_pos.ne'
  field_simp
  ring

theorem abs_Md_le (N : ℕ) (h : 0 < η) (k : Dir → ℝ) : |Md N η k| ≤ 14 * (N : ℝ) ^ 2 * Lib.Torus.jq η k ^ 6 := by
  have h1 := k12_le h k
  have hq := Lib.Torus.jq_pos h k
  have h0 : 0 ≤ (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 8 := by positivity
  have h6 : 0 < Lib.Torus.jq η k ^ 6 := by positivity
  have hN : 0 ≤ (N : ℝ) ^ 2 := by positivity
  unfold Md
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hN, mul_nonneg hN h0, mul_nonneg hN h6.le]

/-- **The integral** (11:451): a function on the box equal to the model up to `O(⟨k⟩⁻⁵)`. -/
theorem slope_integral (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (h : 0 < η) {f : (Dir → ℝ) → ℝ} (hf : IntegrableOn f kbox)
    (hb : ∀ k ∈ kbox, |f k - Md N η k| ≤ C * Lib.Torus.jq η k ^ 5) :
    |4 * η ^ 2 * (((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, f k) - kappa N| ≤ (C + 14 * (N : ℝ) ^ 2) * η := by
  have hM := integrable_Md N h
  have hbox : MeasurableSet kbox := measurableSet_Icc
  have hsplit : ∫ k, Md N η k = (∫ k in kbox, Md N η k) + ∫ k in kboxᶜ, Md N η k :=
    (integral_add_compl hbox hM).symm
  obtain ⟨i5, v5⟩ := Lib.Torus.int5 h
  have hnn : ∀ k, 0 ≤ Lib.Torus.jq η k ^ 5 := fun k => by have := Lib.Torus.jq_pos h k; positivity
  have b1 : |(∫ k in kbox, f k) - ∫ k in kbox, Md N η k| ≤ C * (4 * Real.pi ^ 2 / 3 * η⁻¹) := by
    rw [← integral_sub hf hM.integrableOn, ← v5, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i5.const_mul C).integrableOn
      ((ae_restrict_iff' hbox).2 (Eventually.of_forall hb))).trans ?_
    exact setIntegral_le_integral (i5.const_mul C) (Eventually.of_forall fun k => mul_nonneg hC (hnn k))
  have b2 : |∫ k in kboxᶜ, Md N η k| ≤ 14 * (N : ℝ) ^ 2 * (4 * Real.pi ^ 2 / 3 * η⁻¹) := by
    rw [← v5, ← integral_const_mul, ← Real.norm_eq_abs]
    have hN : 0 ≤ 14 * (N : ℝ) ^ 2 := by positivity
    refine (norm_integral_le_of_norm_le (i5.const_mul (14 * (N : ℝ) ^ 2)).integrableOn
      ((ae_restrict_iff' hbox.compl).2 (Eventually.of_forall fun k hk => ?_))).trans ?_
    · refine (abs_Md_le N h k).trans (mul_le_mul_of_nonneg_left ?_ hN)
      have hq := Lib.Torus.jq_pos h k
      have h1 : Lib.Torus.jq η k ≤ 1 := inv_le_one_of_one_le₀ (Lib.Torus.one_le_jw_of_notMem hk)
      exact pow_le_pow_of_le_one hq.le h1 (by norm_num)
    · exact setIntegral_le_integral (i5.const_mul _) (Eventually.of_forall fun k => mul_nonneg hN (hnn k))
  rw [← integral_Md N h, hsplit, ← mul_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ 4 * η ^ 2 by positivity), abs_mul, abs_of_nonneg (show 0 ≤ ((2 * Real.pi) ^ 4)⁻¹ by positivity)]
  have b3 : |(∫ k in kbox, f k) - ((∫ k in kbox, Md N η k) + ∫ k in kboxᶜ, Md N η k)| ≤
      (C + 14 * (N : ℝ) ^ 2) * (4 * Real.pi ^ 2 / 3 * η⁻¹) := by
    rw [← sub_sub, add_mul]
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  have hp := Real.pi_pos
  have hD : 0 ≤ C + 14 * (N : ℝ) ^ 2 := by positivity
  calc 4 * η ^ 2 * (((2 * Real.pi) ^ 4)⁻¹ * |(∫ k in kbox, f k) - ((∫ k in kbox, Md N η k) + ∫ k in kboxᶜ, Md N η k)|)
      ≤ 4 * η ^ 2 * (((2 * Real.pi) ^ 4)⁻¹ * ((C + 14 * (N : ℝ) ^ 2) * (4 * Real.pi ^ 2 / 3 * η⁻¹))) := by gcongr
    _ = (C + 14 * (N : ℝ) ^ 2) * η * (1 / (3 * Real.pi ^ 2)) := by
        have := h.ne'
        field_simp
        norm_num
    _ ≤ (C + 14 * (N : ℝ) ^ 2) * η * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_gt_three]
    _ = _ := mul_one _

end YMFlow.M2.Proofs.Slope
