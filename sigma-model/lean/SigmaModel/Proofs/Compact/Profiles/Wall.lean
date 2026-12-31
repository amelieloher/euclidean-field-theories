module

public import SigmaModel.Proofs.Compact.Profiles.Primitive
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Convex.Deriv

/-! # Smooth convex wall used by CompactTestParametersExist (P2:L1101). -/

public section

open MeasureTheory Set
namespace SigmaModel.CompactProfiles

theorem wall_exists {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ (↑(⊤ : ENat)) w (Iio c) ∧
      MonotoneOn w (Iio c) ∧ ConvexOn ℝ (Iio c) w ∧
      (∀ x ≤ a, w x = 0) ∧
      ∃ k : ℝ, ∀ x ∈ Ioo b c, w x = (c - x)⁻¹ + k := by
  let g (x : ℝ) := Real.smoothTransition ((x - a) / (b - a)) * (c - x)⁻¹ ^ 2
  let w (x : ℝ) := ∫ v in a..x, g v
  have ha : a ∈ Iio c := hab.trans hbc
  have hb : b ∈ Iio c := hbc
  have hgs : ContDiffOn ℝ (↑(⊤ : ENat)) g (Iio c) := by
    apply ContDiffOn.mul
    · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
    · apply ContDiffOn.pow
      exact (contDiffOn_const.sub contDiffOn_id).inv
        (fun x hx => sub_ne_zero.mpr (ne_of_gt hx))
  have hw := primitive_smoothOn isOpen_Iio ordConnected_Iio hgs ha
  have hd (x : ℝ) (hx : x ∈ Iio c) : HasDerivAt w (g x) x :=
    primitive_hasDerivAt isOpen_Iio ordConnected_Iio hgs.continuousOn ha hx
  have hgn (x : ℝ) : 0 ≤ g x := mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)
  have hgm : MonotoneOn g (Iio c) := by
    intro x hx y hy hxy
    have hcx : 0 < c - x := sub_pos.mpr hx
    have hcy : 0 < c - y := sub_pos.mpr hy
    apply mul_le_mul
    · apply Real.smoothTransition.monotone
      exact div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (sub_pos.mpr hab).le
    · exact pow_le_pow_left₀ (inv_nonneg.mpr hcx.le)
        ((inv_le_inv₀ hcx hcy).mpr (sub_le_sub_left hxy c)) 2
    · positivity
    · exact Real.smoothTransition.nonneg _
  refine ⟨w, hw, ?_, ?_, ?_, w b - (c - b)⁻¹, ?_⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Iio c) hw.continuousOn
    · rw [isOpen_Iio.interior_eq]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Iio.interior_eq]
      intro x hx
      rw [(hd x hx).deriv]
      exact hgn x
  · apply MonotoneOn.convexOn_of_deriv (convex_Iio c) hw.continuousOn
    · rw [isOpen_Iio.interior_eq]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Iio.interior_eq]
      intro x hx y hy hxy
      rw [(hd x hx).deriv, (hd y hy).deriv]
      exact hgm hx hy hxy
  · intro x hxa
    change (∫ v in a..x, g v) = 0
    rw [← intervalIntegral.integral_zero (a := a) (b := x) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro v hv
    have hva : v ≤ a := by
      rw [uIcc_of_ge hxa] at hv
      exact hv.2
    simp [g, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hva) (sub_pos.mpr hab).le)]
  · intro x hx
    have hsub : (∫ v in b..x, g v) = w x - w b := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · exact fun v hv => hd v (ordConnected_Iio.uIcc_subset hb hx.2 hv)
      · exact (hgs.continuousOn.mono
          (ordConnected_Iio.uIcc_subset hb hx.2)).intervalIntegrable
    have hinv : (∫ v in b..x, g v) = (c - x)⁻¹ - (c - b)⁻¹ := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro v hv
        rw [uIcc_of_le hx.1.le] at hv
        have hvc : v < c := hv.2.trans_lt hx.2
        have hg : g v = (c - v)⁻¹ ^ 2 := by
          have harg : 1 ≤ (v - a) / (b - a) :=
            (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right hv.1 a)
          simp [g, Real.smoothTransition.one_of_one_le harg]
        rw [hg]
        have h := (hasDerivAt_const v c).sub (hasDerivAt_id v)
        convert (hasDerivAt_inv (sub_ne_zero.mpr (ne_of_gt hvc))).comp v h using 1
        · rfl
        · simp [inv_pow]
      · exact (hgs.continuousOn.mono
          (ordConnected_Iio.uIcc_subset hb hx.2)).intervalIntegrable
    linarith

end SigmaModel.CompactProfiles
