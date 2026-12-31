module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Moment inequalities for the random coefficients in the bounded-input estimates. -/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace KPZ.BoundedInputProof

public theorem norm_const_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp : 0 < p) (a : ℝ) :
    eLpNorm (fun _ : Ω => a) (ENNReal.ofReal p) P = ENNReal.ofReal |a| := by
  have hP0 : P ≠ 0 := by
    intro he
    have hu := measure_univ (μ := P)
    simp [he] at hu
  rw [eLpNorm_const a (by positivity) hP0, measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]

public theorem norm_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) {X Y : Ω → ℝ}
    (hX : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal a)
    (hY : eLpNorm Y (ENNReal.ofReal p) P ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω => X ω + Y ω) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (a + b) := by
  change eLpNorm (X + Y) (ENNReal.ofReal p) P ≤ _
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp)).trans (add_le_add hX hY)

public theorem norm_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p a b : ℝ} (ha : 0 ≤ a) {X : Ω → ℝ}
    (hX : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω => a * X ω) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (a * b) := by
  change eLpNorm (a • X) (ENNReal.ofReal p) P ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg ha, ENNReal.ofReal_mul ha]
  exact mul_le_mul_of_nonneg_left hX (by positivity)

public theorem norm_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p a c : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hc : 0 ≤ c) {X : Ω → ℝ}
    (hX : eLpNorm X (ENNReal.ofReal (p * a)) P ≤ ENNReal.ofReal c) :
    eLpNorm (fun ω => |X ω| ^ a) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (c ^ a) := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (hX.trans_lt ENNReal.ofReal_lt_top).ne
  simp_rw [← Real.norm_eq_abs]
  rw [eLpNorm_norm_rpow X hm ha, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_rpow_of_nonneg hc ha.le]
  exact ENNReal.rpow_le_rpow hX ha.le

public theorem norm_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q r a b : ℝ} (hh : p.HolderTriple q r) (ha : 0 ≤ a) {X Y : Ω → ℝ}
    (hX : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal a)
    (hY : eLpNorm Y (ENNReal.ofReal q) P ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω => X ω * Y ω) (ENNReal.ofReal r) P ≤ ENNReal.ofReal (a * b) := by
  have := hh.ennrealOfReal
  have hmX := aestronglyMeasurable_of_eLpNorm_ne_top (hX.trans_lt ENNReal.ofReal_lt_top).ne
  have hmY := aestronglyMeasurable_of_eLpNorm_ne_top (hY.trans_lt ENNReal.ofReal_lt_top).ne
  have hc : Continuous (Function.uncurry (· * ·) : ℝ × ℝ → ℝ) :=
    continuous_fst.mul continuous_snd
  have H := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := ENNReal.ofReal r)
    (· * ·) (1 : ℝ≥0) hc hmX hmY
    (ae_of_all _ fun ω => by simp only [_root_.norm_mul, NNReal.coe_one, one_mul, le_refl])
  rw [ENNReal.coe_one, one_mul] at H
  rw [ENNReal.ofReal_mul ha]
  exact H.trans (mul_le_mul hX hY (by positivity) (by positivity))

end KPZ.BoundedInputProof
