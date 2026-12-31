module

public import SigmaModel.Proofs.Cost.TraceLow.Norms
public import Mathlib.Tactic.Ring

/-! The final scalar moment calculation of L5125–L5134, using Young's inequality. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

private theorem constant_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m a : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) :
    eLpNorm (fun _ : Ω => a) (ENNReal.ofReal m) μ = ENNReal.ofReal a := by
  rw [eLpNorm_const _ (by simpa using (zero_lt_one.trans_le hm)) (IsProbabilityMeasure.ne_zero μ),
    Real.enorm_eq_ofReal ha, measure_univ, ENNReal.one_rpow, mul_one]

private theorem add_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m a b : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) {f g : Ω → ℝ}
    (hf : eLpNorm f (ENNReal.ofReal m) μ ≤ ENNReal.ofReal a)
    (hg : eLpNorm g (ENNReal.ofReal m) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => f x + g x) (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hm)).trans (add_le_add hf hg)

/-- The two Young inequalities and the two-radius comparison yield a measurable
majorant with a uniform first-order moment error. -/
theorem combine_errors {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m e C t : ℝ} (hm : 1 ≤ m) (he : 0 < e) (he1 : e ≤ 1)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (ht1 : t ≤ 1 + C * e)
    (F U V W Z : Ω → ℝ)
    (hF : Measurable F) (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hnF : ∀ x, 0 ≤ F x) (hnU : ∀ x, 0 ≤ U x)
    (hnV : ∀ x, 0 ≤ V x) (hnW : ∀ x, 0 ≤ W x)
    (hMF : eLpNorm F (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (C * e))
    (hMU : eLpNorm U (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (C * e ^ 2))
    (hMV : eLpNorm V (ENNReal.ofReal m) μ ≤ ENNReal.ofReal C)
    (hMW : eLpNorm W (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (C * e ^ 2))
    (hZ : ∀ x, Z x ≤ t * ((1 + e) ^ 2 * (1 + F x) +
      (1 + e) * (1 + e⁻¹) * U x + (1 + e) * e ^ 2 * V x + (1 + e⁻¹) * W x)) :
    ∃ G : Ω → ℝ, Measurable G ∧
      eLpNorm G (ENNReal.ofReal m) μ ≤ ENNReal.ofReal ((C + (1 + C) * (3 + 12 * C)) * e) ∧
      ∀ x, 0 ≤ G x ∧ Z x - 1 ≤ G x := by
  let D (x : Ω) := 3 * e + 4 * F x + (4 / e) * U x + (2 * e ^ 2) * V x + (2 / e) * W x
  have heinv : 1 ≤ e⁻¹ := (one_le_inv₀ he).2 he1
  have hD0 (x : Ω) : 0 ≤ D x := by
    have := hnF x
    have := hnU x
    have := hnV x
    have := hnW x
    dsimp [D]
    positivity
  have hD : Measurable D := by
    unfold D
    fun_prop
  have hMF' := scaled_moment (a := 4) (by norm_num) hMF
  have hMU' := scaled_moment (a := 4 / e) (by positivity) hMU
  have hMV' := scaled_moment (a := 2 * e ^ 2) (by positivity) hMV
  have hMW' := scaled_moment (a := 2 / e) (by positivity) hMW
  have hMc : eLpNorm (fun _ : Ω => 3 * e) (ENNReal.ofReal m) μ ≤
      ENNReal.ofReal (3 * e) := (constant_bound hm (by positivity)).le
  have hDM := add_bound hm (by positivity) (by positivity)
    (add_bound hm (by positivity) (by positivity)
      (add_bound hm (by positivity) (by positivity)
        (add_bound hm (by positivity) (by positivity) hMc hMF') hMU') hMV') hMW'
  have hDM' : eLpNorm D (ENNReal.ofReal m) μ ≤ ENNReal.ofReal ((3 + 12 * C) * e) := by
    refine hDM.trans (ENNReal.ofReal_le_ofReal ?_)
    have he2 : e ^ 2 ≤ e := by nlinarith only [mul_le_mul_of_nonneg_left he1 he.le]
    have h1 : 4 / e * (C * e ^ 2) = 4 * C * e := by field_simp
    have h2 : 2 / e * (C * e ^ 2) = 2 * C * e := by field_simp
    rw [h1, h2]
    nlinarith only [mul_le_mul_of_nonneg_right he2 hC]
  let G (x : Ω) := C * e + (1 + C) * D x
  have hG0 (x : Ω) : 0 ≤ G x := add_nonneg (mul_nonneg hC he.le)
    (mul_nonneg (by positivity) (hD0 x))
  refine ⟨G, by unfold G; fun_prop, ?_, fun x => ⟨hG0 x, ?_⟩⟩
  · have hc : eLpNorm (fun _ : Ω => C * e) (ENNReal.ofReal m) μ ≤
        ENNReal.ofReal (C * e) := (constant_bound hm (mul_nonneg hC he.le)).le
    have hh := add_bound hm (by positivity) (by positivity) hc
      (scaled_moment (a := 1 + C) (by positivity) hDM')
    refine hh.trans (le_of_eq ?_)
    congr 1
    ring
  · have h1 : (1 + e) ^ 2 ≤ 1 + 3 * e := by nlinarith [mul_le_mul_of_nonneg_left he1 he.le]
    have h2 : (1 + e) ^ 2 ≤ 4 := by nlinarith [mul_le_mul_of_nonneg_left he1 he.le]
    have h3 : (1 + e) * (1 + e⁻¹) ≤ 4 / e := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ 2 * (2 * e⁻¹) := mul_le_mul (by linarith) (by linarith)
          (by positivity) (by norm_num)
        _ = _ := by ring
    have h4 : (1 + e) * e ^ 2 ≤ 2 * e ^ 2 := by gcongr; linarith
    have h5 : 1 + e⁻¹ ≤ 2 / e := by rw [div_eq_mul_inv]; linarith
    have hinner : (1 + e) ^ 2 * (1 + F x) + (1 + e) * (1 + e⁻¹) * U x +
        (1 + e) * e ^ 2 * V x + (1 + e⁻¹) * W x ≤ 1 + D x := by
      dsimp [D]
      nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (hnF x),
        mul_le_mul_of_nonneg_right h3 (hnU x), mul_le_mul_of_nonneg_right h4 (hnV x),
        mul_le_mul_of_nonneg_right h5 (hnW x)]
    have hmain := (hZ x).trans (mul_le_mul_of_nonneg_left hinner ht)
    have htop := hmain.trans (mul_le_mul_of_nonneg_right ht1 (add_nonneg zero_le_one (hD0 x)))
    have hc : C * e ≤ C := by simpa using mul_le_mul_of_nonneg_left he1 hC
    dsimp only [G]
    nlinarith only [htop, mul_le_mul_of_nonneg_right hc (hD0 x)]

end SigmaModel.CostTraceLow
