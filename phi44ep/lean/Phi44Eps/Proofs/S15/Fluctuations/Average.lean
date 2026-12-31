module

public import Phi44Eps.Statements.S9.ObservationBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exponential moments of averages

Paper `paper/phi44eps.tex`, proof of Lemma 15.4 (lines 5617–5627): "The exponential function is convex", so a combination `∑ a_z f(z)` with `∑ |a_z| ≤ L` has the exponential moments of the numbers `± L f(z)`
(`exp_sum_le`). For the fluctuation `Y - E'[Y]` with the law of `K f` (e.src.fluct) this bounds the exponential moments of every linear function (`exp_fluctuation_le`).
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.Fluctuations

variable {X : Type} [Fintype X]

/-- Convexity of the exponential function, for one field. -/
private theorem exp_sum_pointwise (a f : X → ℝ) (t : ℝ) (hS : 0 < ∑ z, |a z|) :
    Real.exp (t * ∑ z, a z * f z) ≤ ∑ z, |a z| / (∑ z, |a z|) * Real.exp (SignType.sign (a z) * (∑ z, |a z|) * t * f z) := by
  set S := ∑ z, |a z| with hSd
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun z => |a z| / S) (p := fun z => SignType.sign (a z) * S * t * f z)
    (fun z _ => div_nonneg (abs_nonneg _) hS.le) (by rw [← Finset.sum_div, ← hSd, div_self hS.ne']) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  calc t * (a z * f z) = t * ((SignType.sign (a z) * |a z|) * f z) := by rw [sign_mul_abs]
    _ = _ := by field_simp

/-- The exponential moments of `∑ a_z f(z)` with `∑ |a_z| ≤ L`. -/
theorem exp_sum_le {ν : Measure (X → ℝ)} [IsProbabilityMeasure ν] {A L : ℝ} (hA : 0 ≤ A)
    (h : ∀ (t : ℝ) (z : X), Integrable (fun f => Real.exp (t * f z)) ν ∧ ∫ f, Real.exp (t * f z) ∂ν ≤ Real.exp (A * t ^ 2)) {a : X → ℝ} (ha : ∑ z, |a z| ≤ L) (t : ℝ) :
    Integrable (fun f => Real.exp (t * ∑ z, a z * f z)) ν ∧ ∫ f, Real.exp (t * ∑ z, a z * f z) ∂ν ≤ Real.exp (A * (L * t) ^ 2) := by
  have hS0 : 0 ≤ ∑ z, |a z| := Finset.sum_nonneg fun z _ => abs_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · have h0 (z : X) : a z = 0 := abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun z _ => abs_nonneg _).1 hS.symm z (Finset.mem_univ z))
    simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero, Real.exp_zero]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    exact Real.one_le_exp (by positivity)
  · have hi : Integrable (fun f : X → ℝ => ∑ z, |a z| / (∑ z, |a z|) * Real.exp (SignType.sign (a z) * (∑ z, |a z|) * t * f z)) ν :=
      integrable_finsetSum _ fun z _ => (h _ z).1.const_mul _
    have hI : Integrable (fun f : X → ℝ => Real.exp (t * ∑ z, a z * f z)) ν :=
      hi.mono' (by fun_prop : Measurable fun f : X → ℝ => Real.exp (t * ∑ z, a z * f z)).aestronglyMeasurable (.of_forall fun f => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact exp_sum_pointwise a f t hS)
    refine ⟨hI, (integral_mono hI hi fun f => exp_sum_pointwise a f t hS).trans ?_⟩
    rw [integral_finsetSum _ fun z _ => (h _ z).1.const_mul _]
    calc _ ≤ ∑ z, |a z| / (∑ z, |a z|) * Real.exp (A * (L * t) ^ 2) := Finset.sum_le_sum fun z _ => by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ((h _ z).2.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hA))) (div_nonneg (abs_nonneg _) hS0)
          have h1 : (SignType.sign (a z) : ℝ) ^ 2 ≤ 1 := by
            rcases lt_trichotomy (a z) 0 with h | h | h
            · simp [sign_neg h]
            · simp [h]
            · simp [sign_pos h]
          have h2 : (∑ z, |a z|) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hS0 ha 2
          calc _ = (SignType.sign (a z) : ℝ) ^ 2 * ((∑ z, |a z|) ^ 2 * t ^ 2) := by ring
            _ ≤ 1 * (L ^ 2 * t ^ 2) := mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg t)) (by positivity) zero_le_one
            _ = _ := by ring
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hS.ne', one_mul]

/-- The exponential moments of a linear function of the fluctuation in e.src.fluct. -/
theorem exp_fluctuation_le {P : Measure (X → ℝ)} {ε C r L : ℝ} (hr : 0 < r) {K : X → X → ℝ} (hF : HasSmoothFluctuation ε C r K (fun k : X → ℝ => k) P) {b : X → ℝ} (hb : ∑ z, |∑ x, b x * K x z| ≤ L) (t : ℝ) :
    Integrable (fun k => Real.exp (t * ∑ x, b x * (k x - ∫ k', k' x ∂P))) P ∧
      ∫ k, Real.exp (t * ∑ x, b x * (k x - ∫ k', k' x ∂P)) ∂P ≤ Real.exp (|C| * r ^ (-3 - alphaExp ε) * (L * t) ^ 2) := by
  obtain ⟨-, ν, hν, hexp, -, hlaw⟩ := hF
  have hr1 : 0 < r ^ (-3 - alphaExp ε) := Real.rpow_pos_of_pos hr _
  have hexp' (t : ℝ) (z : X) : Integrable (fun f : X → ℝ => Real.exp (t * f z)) ν ∧ ∫ f, Real.exp (t * f z) ∂ν ≤ Real.exp (|C| * r ^ (-3 - alphaExp ε) * t ^ 2) := by
    refine ⟨(hexp t z).1, (hexp t z).2.trans (Real.exp_le_exp.2 ?_)⟩
    calc C * t ^ 2 * r ^ (-3 - alphaExp ε) = C * (t ^ 2 * r ^ (-3 - alphaExp ε)) := by ring
      _ ≤ |C| * (t ^ 2 * r ^ (-3 - alphaExp ε)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = _ := by ring
  obtain ⟨h1, h2⟩ := exp_sum_le (mul_nonneg (abs_nonneg C) hr1.le) hexp' hb t
  have hswap (f : X → ℝ) : ∑ z, (∑ x, b x * K x z) * f z = ∑ x, b x * ∑' z, K x z * f z := by
    simp only [tsum_fintype, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [hswap] at h1 h2
  have mG : Measurable fun u : X → ℝ => Real.exp (t * ∑ x, b x * u x) := by fun_prop
  have m1 : Measurable fun (k : X → ℝ) x => k x - ∫ k', k' x ∂P := by fun_prop
  have m2 : Measurable fun (f : X → ℝ) x => ∑' z, K x z * f z := by simp only [tsum_fintype]; fun_prop
  constructor
  · have h3 : Integrable (fun u : X → ℝ => Real.exp (t * ∑ x, b x * u x)) (ν.map fun (f : X → ℝ) x => ∑' z, K x z * f z) :=
      (integrable_map_measure mG.aestronglyMeasurable m2.aemeasurable).2 h1
    rw [← hlaw] at h3
    exact (integrable_map_measure mG.aestronglyMeasurable m1.aemeasurable).1 h3
  · have h3 := integral_map (μ := P) m1.aemeasurable (f := fun u : X → ℝ => Real.exp (t * ∑ x, b x * u x)) mG.aestronglyMeasurable
    have h4 := integral_map (μ := ν) m2.aemeasurable (f := fun u : X → ℝ => Real.exp (t * ∑ x, b x * u x)) mG.aestronglyMeasurable
    rw [← h3, hlaw, h4]
    exact h2

end Phi44Eps.Proofs.Fluctuations
