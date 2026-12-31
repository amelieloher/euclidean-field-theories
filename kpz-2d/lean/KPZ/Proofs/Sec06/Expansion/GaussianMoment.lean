module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Real.Sqrt

/-! Gaussian tails imply the exponential moment required in
Theorem 6.4 (Step 5 of the proof). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

/-- A common tail and mass bound implies a common Gaussian moment,
including a possible atom at radius zero. -/
public theorem gaussianMoment_of_tail {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [MeasurableSpace E] (μ : Measure E) (r : E → ℝ),
      Measurable r → (∀ x, 0 ≤ r x) → μ univ ≤ ENNReal.ofReal M →
      (∀ R : ℝ, 0 ≤ R → μ {x | R < r x} ≤ ENNReal.ofReal (M * Real.exp (-γ*R^2))) →
      ∫⁻ x, ENNReal.ofReal (Real.exp ((r x)^2/C)) ∂μ ≤ ENNReal.ofReal C := by
  let decay := γ/2
  have hdecay : 0 < decay := half_pos hγ
  let q := ENNReal.ofReal (Real.exp (-decay))
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hdecay))
  let D := (ENNReal.ofReal (M*Real.exp (γ+decay))) * (1-q)⁻¹
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by simpa only [ne_eq,ENNReal.inv_eq_top] using (tsub_pos_of_lt hq).ne')
  let C := max (decay⁻¹) D.toReal
  have hC : 0 < C := (inv_pos.mpr hdecay).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro E _ μ r hr hr₀ hm htail
  let S (j : ℕ) := {x | (j:ℝ) ≤ (r x)^2}
  let f (j : ℕ) : E → ℝ≥0∞ :=
    (S j).indicator (fun _ => ENNReal.ofReal (Real.exp (decay*(j+1))))
  have hS (j) : MeasurableSet (S j) := measurableSet_le measurable_const (hr.pow_const 2)
  have hf (j) : Measurable (f j) := measurable_const.indicator (hS j)
  have htail' (j : ℕ) : μ (S j) ≤ ENNReal.ofReal (M * Real.exp (-γ*((j:ℝ)-1))) := by
    by_cases hj : j = 0
    · subst j
      refine (measure_mono (subset_univ _)).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [Nat.cast_zero,zero_sub,mul_neg,mul_one,neg_neg]
      exact le_mul_of_one_le_right hM.le (Real.one_le_exp_iff.mpr hγ.le)
    · have hJ : 0 ≤ (j:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Nat.pos_of_ne_zero hj)
      let R := Real.sqrt ((j:ℝ)-1)
      have hR : 0 ≤ R := Real.sqrt_nonneg _
      have hRsq : R^2 = (j:ℝ)-1 := Real.sq_sqrt hJ
      have hh : S j ⊆ {x | R < r x} := by
        intro x hx
        by_contra hn
        have hsq := pow_le_pow_left₀ (hr₀ x) (le_of_not_gt hn) 2
        rw [hRsq] at hsq
        change (j:ℝ) ≤ (r x)^2 at hx
        linarith only [hx,hsq]
      refine (measure_mono hh).trans ?_
      simpa only [hRsq] using htail R hR
  have hpoint (x : E) :
      ENNReal.ofReal (Real.exp ((r x)^2/C)) ≤ ∑' j, f j x := by
    let j := ⌊(r x)^2⌋₊
    have hj : (j:ℝ) ≤ (r x)^2 := Nat.floor_le (sq_nonneg _)
    have hj' : (r x)^2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [show f j x = ENNReal.ofReal (Real.exp (decay*(j+1))) from
      indicator_of_mem (show x ∈ S j from hj) _]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hC, mul_right_comm]
    have hdecayC : 1 ≤ decay*C := by
      rw [mul_comm decay C,← div_le_iff₀ hdecay,one_div]
      exact le_max_left _ _
    exact hj'.le.trans (le_mul_of_one_le_left (by positivity) hdecayC)
  have hgeom : ∑' j, q^j = (1-q)⁻¹ := ENNReal.tsum_geometric _
  calc
    _ ≤ ∫⁻ x, ∑' j, f j x ∂μ := lintegral_mono hpoint
    _ = ∑' j, ∫⁻ x, f j x ∂μ := lintegral_tsum (fun j => (hf j).aemeasurable)
    _ ≤ ∑' j, ENNReal.ofReal (M*Real.exp (γ+decay))*q^j := by
      apply ENNReal.tsum_le_tsum
      intro j
      dsimp only [f]
      rw [lintegral_indicator (hS j),lintegral_const,Measure.restrict_apply_univ]
      refine (mul_le_mul' le_rfl (htail' j)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,show q^j = ENNReal.ofReal (Real.exp (-decay*j)) by
        dsimp only [q]
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul,mul_comm],
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
      congr 2
      dsimp only [decay]
      ring
    _ = D := by rw [ENNReal.tsum_mul_left,hgeom]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal hD]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

end KPZ.Expansion
