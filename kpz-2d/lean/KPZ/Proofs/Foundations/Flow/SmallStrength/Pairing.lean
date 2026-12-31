module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Moments
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Decay of the covariance terms for a difference of two centres
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.SmallStrengthProof

/-- Both coefficients in the drift identity are bounded by an integrable exponential in the
remaining smoothing time. One power of the mixing estimate suffices for the bracket. -/
public theorem pairing_decay (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ v : ℝ, 0 ≤ v → ∀ s : ℝ, 0 < s → ∀ h : Height, IsPeriodic l h → ∀ x y : Plane,
      let m := maximiser s h x
      let n := maximiser s h y
      let Q := pairing η d v l
      |Q m m - Q m n - Q n m + Q n n| ≤ B * v * Real.exp (-c * s) ∧
      |Q m m - Q n n| ≤ B * v * Real.exp (-c * s) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C, c, hc, hmix⟩ := smoothedHeightMixing l hl hlt
  let D := max C (2 * Real.exp c)
  let K := max 1 (rescale d η.autocorr 0)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hD : 0 < D := (mul_pos (by norm_num) (Real.exp_pos c)).trans_le (le_max_right _ _)
  refine ⟨2 * D * K, c, by positivity, hc, ?_⟩
  intro v hv s hs h hh x y
  dsimp only
  let m := maximiser s h x
  let n := maximiser s h y
  let w := torusPotential η d v l
  let (z : Plane) : IsProbabilityMeasure (maximiser s h z) :=
    (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh) s
      hs).1 z
  have hw : Continuous w := moments_continuous_periodized_pairPotential η hd hl
  have hwb (z : Plane) : |w z| ≤ v * K := by
    obtain ⟨h0, hb⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl z
    change |periodize l (pairPotential η d v) z| ≤ _
    rw [abs_of_nonneg h0]
    exact hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
  have test {f : Plane → ℝ} (hf : Measurable f) (hper : IsPeriodic l f)
      (hb : ∀ z, |f z| ≤ v * K) :
      |(∫ z, f z ∂m) - ∫ z, f z ∂n| ≤ v * K * (D * Real.exp (-c * s)) := by
    by_cases hv0 : v = 0
    · have he (z : Plane) : f z = 0 := by
        simpa [hv0] using hb z
      simp [he, hv0]
    by_cases hlarge : 1 ≤ s
    · have hb0 : 0 < v * K := mul_pos (lt_of_le_of_ne hv (Ne.symm hv0)) hK
      have htest := (hmix s hlarge h hh x y).2.2 (fun z => f z / (v * K))
        (hf.div_const _) (fun a ha z => by dsimp only; rw [hper a ha z]) (fun z => by
          rw [abs_div, abs_of_pos hb0, div_le_one hb0]
          exact hb z)
      simp only [integral_div, ← sub_div, abs_div, abs_of_pos hb0] at htest
      calc
        _ ≤ C * Real.exp (-c * s) * (v * K) := (div_le_iff₀ hb0).mp htest
        _ ≤ D * Real.exp (-c * s) * (v * K) := by
          gcongr
          exact le_max_left _ _
        _ = _ := mul_comm _ _
    · have he : 2 ≤ D * Real.exp (-c * s) := calc
        2 = (2 * Real.exp c) * Real.exp (-c) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ D * Real.exp (-c * s) := by
          gcongr
          · exact le_max_right _ _
          · nlinarith [not_le.mp hlarge]
      calc
        _ ≤ |∫ z, f z ∂m| + |∫ z, f z ∂n| := abs_sub _ _
        _ ≤ v * K + v * K := add_le_add (KPZ.abs_integral_le_const hb) (KPZ.abs_integral_le_const
          hb)
        _ = v * K * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg hv hK.le)
  have inner (z : Plane) :
      |(∫ u, w (z - u) ∂m) - ∫ u, w (z - u) ∂n| ≤ v * K * (D * Real.exp (-c * s)) :=
    test (hw.measurable.comp (measurable_const.sub measurable_id)) (fun a ha u => by
      rw [show z - (u + a) = (z - u) + (-a) by abel]
      exact WeightAux.periodize_add_lattice l _ _ (WeightAux.neg_mem_lattice ha))
      (fun u => hwb _)
  have inner_meas (μ : Measure Plane) [IsProbabilityMeasure μ] :
      Measurable (fun z => ∫ u, w (z - u) ∂μ) :=
    (((hw.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable).integral_prod_right'
      (ν := μ)).measurable
  have inner_bound (μ : Measure Plane) [IsProbabilityMeasure μ] (z : Plane) :
      |∫ u, w (z - u) ∂μ| ≤ v * K := KPZ.abs_integral_le_const (fun _ => hwb _)
  have line (μ : Measure Plane) [IsProbabilityMeasure μ] :
      |pairing η d v l μ m - pairing η d v l μ n| ≤ v * K * (D * Real.exp (-c * s)) := by
    have hi (ν : Measure Plane) [IsProbabilityMeasure ν] :
        Integrable (fun z => ∫ u, w (z - u) ∂ν) μ :=
      Integrable.of_bound (inner_meas ν).aestronglyMeasurable _ (ae_of_all _ (inner_bound ν))
    rw [pairing, pairing, ← integral_sub (hi m) (hi n)]
    exact KPZ.abs_integral_le_const inner
  have col :
      |pairing η d v l m n - pairing η d v l n n| ≤ v * K * (D * Real.exp (-c * s)) :=
    test (inner_meas n) (fun a ha z => by
      congr 1
      funext u
      rw [show z + a - u = z - u + a by abel]
      exact WeightAux.periodize_add_lattice l _ _ ha) (inner_bound n)
  change |pairing η d v l m m - pairing η d v l m n - pairing η d v l n m +
      pairing η d v l n n| ≤ _ ∧ |pairing η d v l m m - pairing η d v l n n| ≤ _
  constructor
  · rw [show pairing η d v l m m - pairing η d v l m n - pairing η d v l n m +
        pairing η d v l n n =
        (pairing η d v l m m - pairing η d v l m n) -
        (pairing η d v l n m - pairing η d v l n n) by ring]
    exact (abs_sub _ _).trans ((add_le_add (line m) (line n)).trans_eq (by ring))
  · rw [show pairing η d v l m m - pairing η d v l n n =
        (pairing η d v l m m - pairing η d v l m n) +
        (pairing η d v l m n - pairing η d v l n n) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (line m) col).trans_eq (by ring))

end KPZ.Foundations.SmallStrengthProof
