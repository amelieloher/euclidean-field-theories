module

public import KPZ.Defs.WeakExpansion
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The representative and distance in the open cell used in the covariance integrals. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.MeasurementExpansion

public theorem cell_geometry {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (x : Plane) :
    (x ∈ cell l → torusRepresentative l x = x ∧ torusNorm l x = ‖x‖) ∧
    (x ∉ cell l → l.toReal ≤ 2 * ‖x‖) := by
  have hL := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hc : x ∈ cell l ↔ ∀ i, |x i| < l.toReal / 2 := by
    change (∀ i, ENNReal.ofReal (2 * |x i|) < l) ↔ _
    rw [← ENNReal.ofReal_toReal hlt.ne]
    simp only [ENNReal.ofReal_lt_ofReal_iff hL, ENNReal.toReal_ofReal hL.le]
    constructor <;> intro H i <;> specialize H i <;> linarith
  constructor
  · intro hx
    have H := hc.mp hx
    constructor
    · ext i
      have hh := abs_lt.mp (H i)
      have hlo : -(1 / 2 : ℝ) < x i / l.toReal := (lt_div_iff₀ hL).mpr (by linarith)
      have hhi : x i / l.toReal < 1 / 2 := (div_lt_iff₀ hL).mpr (by linarith)
      have hf : ⌊x i / l.toReal + 1 / 2⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
      change x i - l.toReal * (⌊x i / l.toReal + 1 / 2⌋ : ℝ) = x i
      rw [hf, Int.cast_zero, mul_zero, sub_zero]
    · unfold torusNorm
      apply le_antisymm
      · simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := x)
          (WeightAux.zero_mem_lattice l)
      · rw [Metric.le_infDist ⟨0, WeightAux.zero_mem_lattice l⟩]
        rintro y ⟨m, rfl⟩
        rw [dist_eq_norm]
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        apply Finset.sum_le_sum
        intro i _
        change (x i) ^ 2 ≤ (x i - l.toReal * (m i : ℝ)) ^ 2
        by_cases hm : m i = 0
        · simp [hm]
        · have hm' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hm
          have ha : l.toReal ≤ |l.toReal * (m i : ℝ)| := by
            rw [abs_mul, abs_of_pos hL]
            exact le_mul_of_one_le_right hL.le hm'
          have ht := abs_sub (x i) (x i - l.toReal * (m i : ℝ))
          rw [sub_sub_cancel] at ht
          have hs : |x i| ≤ |x i - l.toReal * (m i : ℝ)| := by
            linarith only [H i, ha, ht]
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  · intro hx
    rw [hc, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have hb : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    linarith only [not_lt.mp hi, hb]

public theorem cell_origin {l : ℝ≥0∞} (hl : 1 ≤ l) : (0 : Plane) ∈ cell l := by
  intro i
  simpa only [PiLp.zero_apply, abs_zero, mul_zero, ENNReal.ofReal_zero] using
    (zero_lt_one.trans_le hl : 0 < l)

end KPZ.MeasurementExpansion
