module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A weighted second-moment bound

If `R = c ∑_{y∈S} w_y (a_y + b_y)` with nonnegative weights and nonnegative random variables, then
`𝔼 R² ≤ c² (∑ w) ∑ w_y (2𝔼a_y² + 2𝔼b_y²)` (Cauchy–Schwarz for the weights `w`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.DynExist

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem lintegral_weighted_sq_le (S : Finset ι) {w : ι → ℝ} (hw : ∀ y, 0 ≤ w y) {c : ℝ}
    {a b : ι → Ω → ℝ}
    (ham : ∀ y, AEMeasurable (a y) P) (hbm : ∀ y, AEMeasurable (b y) P) {Ea Eb : ι → ℝ≥0∞}
    (hEa : ∀ y, ∫⁻ ω, ENNReal.ofReal (a y ω ^ 2) ∂P ≤ Ea y)
    (hEb : ∀ y, ∫⁻ ω, ENNReal.ofReal (b y ω ^ 2) ∂P ≤ Eb y) :
    ∫⁻ ω, ENNReal.ofReal ((c * ∑ y ∈ S, w y * (a y ω + b y ω)) ^ 2) ∂P ≤
      ENNReal.ofReal (c ^ 2 * ∑ y ∈ S, w y) * ∑ y ∈ S, ENNReal.ofReal (w y) * (2 * Ea y + 2 * Eb y) := by
  have hpt : ∀ ω, (c * ∑ y ∈ S, w y * (a y ω + b y ω)) ^ 2 ≤
      c ^ 2 * (∑ y ∈ S, w y) * ∑ y ∈ S, w y * (2 * a y ω ^ 2 + 2 * b y ω ^ 2) := fun ω => by
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun y => w y * (a y ω + b y ω))
      (f := w) (g := fun y => w y * (a y ω + b y ω) ^ 2) (fun y _ => hw y)
      (fun y _ => mul_nonneg (hw y) (sq_nonneg _)) (fun y _ => by
        have : (w y * (a y ω + b y ω)) ^ 2 = w y * (w y * (a y ω + b y ω) ^ 2) := by ring
        exact this.le)
    have h2 : ∑ y ∈ S, w y * (a y ω + b y ω) ^ 2 ≤ ∑ y ∈ S, w y * (2 * a y ω ^ 2 + 2 * b y ω ^ 2) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a y ω - b y ω)]) (hw y)
    calc (c * ∑ y ∈ S, w y * (a y ω + b y ω)) ^ 2
        = c ^ 2 * (∑ y ∈ S, w y * (a y ω + b y ω)) ^ 2 := by ring
      _ ≤ c ^ 2 * ((∑ y ∈ S, w y) * ∑ y ∈ S, w y * (a y ω + b y ω) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
      _ ≤ c ^ 2 * ((∑ y ∈ S, w y) * ∑ y ∈ S, w y * (2 * a y ω ^ 2 + 2 * b y ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun y _ => hw y))
            (sq_nonneg c)
      _ = _ := by ring
  calc ∫⁻ ω, ENNReal.ofReal ((c * ∑ y ∈ S, w y * (a y ω + b y ω)) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (c ^ 2 * (∑ y ∈ S, w y)) *
          ∑ y ∈ S, ENNReal.ofReal (w y) * (2 * ENNReal.ofReal (a y ω ^ 2) + 2 * ENNReal.ofReal (b y ω ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (ENNReal.ofReal_le_ofReal (hpt ω)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun y _ => hw y))]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (hw y)
          (by nlinarith [sq_nonneg (a y ω), sq_nonneg (b y ω)]))]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.ofReal_mul (hw y), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = ENNReal.ofReal (c ^ 2 * (∑ y ∈ S, w y)) *
          ∑ y ∈ S, ENNReal.ofReal (w y) * (2 * ∫⁻ ω, ENNReal.ofReal (a y ω ^ 2) ∂P +
            2 * ∫⁻ ω, ENNReal.ofReal (b y ω ^ 2) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum']
        · congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (by exact (ENNReal.measurable_ofReal.comp_aemeasurable
              ((ham y).pow_const 2)).const_mul _), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
        · intro y _
          exact (ENNReal.measurable_ofReal.comp_aemeasurable ((ham y).pow_const 2)).const_mul 2 |>.add
            ((ENNReal.measurable_ofReal.comp_aemeasurable ((hbm y).pow_const 2)).const_mul 2) |>.const_mul _
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ => mul_le_mul' le_rfl ?_)
        exact add_le_add (mul_le_mul' le_rfl (hEa y)) (mul_le_mul' le_rfl (hEb y))

/-- `∫ ofReal (c f) ≤ ofReal c * ∫ ofReal f` (equality). -/
theorem lintegral_ofReal_const_mul {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ ω, ENNReal.ofReal (c * f ω) ∂P = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Additivity of `∫ ofReal` for nonnegative a.e. measurable functions. -/
theorem lintegral_ofReal_add {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) (hfm : AEMeasurable f P) :
    ∫⁻ ω, ENNReal.ofReal (f ω + g ω) ∂P = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P + ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
  simp_rw [ENNReal.ofReal_add (hf _) (hg _)]
  exact lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable hfm) _

/-- Subadditivity of `∫ ofReal` over a finite sum of nonnegative a.e. measurable functions. -/
theorem lintegral_ofReal_sum {J : Finset ι} {f : ι → Ω → ℝ} (hf0 : ∀ j ω, 0 ≤ f j ω)
    (hm : ∀ j ∈ J, AEMeasurable (f j) P) :
    ∫⁻ ω, ENNReal.ofReal (∑ j ∈ J, f j ω) ∂P = ∑ j ∈ J, ∫⁻ ω, ENNReal.ofReal (f j ω) ∂P := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hf0 j _]
  exact lintegral_finsetSum' _ fun j hj => ENNReal.measurable_ofReal.comp_aemeasurable (hm j hj)

end Phi44.Proofs.DynExist
