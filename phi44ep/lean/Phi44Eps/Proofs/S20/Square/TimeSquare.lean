module

public import Phi44Eps.Statements.S20.GainStatements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini in `L²` and the time integral of the errors

Paper `paper/phi44eps.tex`, lines 9006 and 9012. `fubini_sq` is the expansion of the expected square of a time integral, for a function that is square integrable in the time and the
chance variable together. `time_bound` integrates the errors at the levels `(t,s)`: all of them are at most a constant times
`(ε + e^{-t} + e^{-s}) e^{-|t-s|} + e^{-t-s}`, and the integral over the square `[0,K-1]²` is bounded, because `ε K ≤ 2`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerSquare

/-- Fubini's theorem for the expectation of the square of an integral. -/
theorem fubini_sq {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T} {P : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure P]
    {a : T × Ω → ℝ} (ha : Measurable a) (h2 : Integrable (fun p => a p ^ 2) (μ.prod P)) :
    Integrable (fun ω => (∫ t, a (t, ω) ∂μ) ^ 2) P ∧
      Integrable (fun p : T × T => ∫ ω, a (p.1, ω) * a (p.2, ω) ∂P) (μ.prod μ) ∧
      ∫ ω, (∫ t, a (t, ω) ∂μ) ^ 2 ∂P = ∫ p : T × T, ∫ ω, a (p.1, ω) * a (p.2, ω) ∂P ∂μ.prod μ := by
  let f : (T × T) × Ω → ℝ := fun p => a (p.1.1, p.2) * a (p.1.2, p.2)
  have m1 : Measurable fun p : (T × T) × Ω => (p.1.1, p.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun p : (T × T) × Ω => (p.1.2, p.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable f := (ha.comp m1).mul (ha.comp m2)
  have hswap : Integrable (fun q : Ω × T => a (q.2, q.1) ^ 2) (P.prod μ) := h2.swap
  -- the square at one of the two times is integrable over both times
  have i2 : Integrable (fun p : (T × T) × Ω => a (p.1.2, p.2) ^ 2) ((μ.prod μ).prod P) := by
    rw [← (measurePreserving_prodAssoc μ μ P).symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact h2.comp_snd μ
  have i1 : Integrable (fun p : (T × T) × Ω => a (p.1.1, p.2) ^ 2) ((μ.prod μ).prod P) := by
    have hs : MeasurePreserving (Prod.map Prod.swap id : (T × T) × Ω → (T × T) × Ω) ((μ.prod μ).prod P) ((μ.prod μ).prod P) :=
      Measure.measurePreserving_swap.prod (.id P)
    exact hs.integrable_comp_of_integrable i2
  have hi : Integrable f ((μ.prod μ).prod P) := by
    refine (i1.add i2).mono' hf.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [f, Pi.add_apply]
    constructor <;> nlinarith only [sq_nonneg (a (p.1.1, p.2) + a (p.1.2, p.2)), sq_nonneg (a (p.1.1, p.2) - a (p.1.2, p.2)), sq_nonneg (a (p.1.1, p.2)), sq_nonneg (a (p.1.2, p.2))]
  have hleft (ω : Ω) : (∫ p, f (p, ω) ∂μ.prod μ) = (∫ t, a (t, ω) ∂μ) ^ 2 := by
    rw [pow_two]
    exact integral_prod_mul (fun t => a (t, ω)) fun t => a (t, ω)
  refine ⟨hi.integral_prod_right.congr (.of_forall hleft), hi.integral_prod_left, ?_⟩
  simp_rw [← hleft]
  exact (integral_integral_swap hi).symm

/-- The rate of the errors at the levels `(t,s)`. -/
@[expose] noncomputable def errRate (ε t s : ℝ) : ℝ :=
  (ε + Real.exp (-t) + Real.exp (-s)) * Real.exp (-|t - s|) + Real.exp (-t) * Real.exp (-s)

theorem errRate_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t s : ℝ) : 0 ≤ errRate ε t s := by
  unfold errRate
  positivity

theorem continuous_errRate (ε : ℝ) : Continuous fun p : ℝ × ℝ => errRate ε p.1 p.2 := by
  unfold errRate
  fun_prop

private theorem errRate_le {ε : ℝ} (hε : 0 ≤ ε) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    errRate ε t s ≤ (ε + 3 * Real.exp (-(t / 2))) * Real.exp (-(|t - s| / 2)) := by
  have h0 := abs_nonneg (t - s)
  have h1 := le_abs_self (t - s)
  have h2 := neg_abs_le (t - s)
  have e0 : Real.exp (-|t - s|) ≤ Real.exp (-(|t - s| / 2)) := Real.exp_le_exp.2 (by linarith)
  have e1 : Real.exp (-t) * Real.exp (-|t - s|) ≤ Real.exp (-(t / 2)) * Real.exp (-(|t - s| / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-s) * Real.exp (-|t - s|) ≤ Real.exp (-(t / 2)) * Real.exp (-(|t - s| / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-t) * Real.exp (-s) ≤ Real.exp (-(t / 2)) * Real.exp (-(|t - s| / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : |t - s| ≤ t + s := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have e4 := mul_le_mul_of_nonneg_left e0 hε
  unfold errRate
  linarith

private theorem integral_exp_half (a b : ℝ) : ∫ s in a..b, Real.exp (s / 2) = 2 * (Real.exp (b / 2) - Real.exp (a / 2)) := by
  rw [intervalIntegral.integral_comp_div (fun s => Real.exp s) two_ne_zero, integral_exp, smul_eq_mul]

private theorem inner_le {L t : ℝ} (ht : t ∈ Icc 0 L) : ∫ s in (0 : ℝ)..L, Real.exp (-(|t - s| / 2)) ≤ 4 := by
  have hc : Continuous fun s : ℝ => Real.exp (-(|t - s| / 2)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t L)]
  have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-(|t - s| / 2)) = Real.exp (-(t / 2)) * (2 * (Real.exp (t / 2) - Real.exp (0 / 2))) := by
    rw [← integral_exp_half, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [← Real.exp_add, abs_of_nonneg (by linarith [hs.2])]
    congr 1; ring
  have h2 : ∫ s in t..L, Real.exp (-(|t - s| / 2)) = Real.exp (t / 2) * (2 * (Real.exp (-t / 2) - Real.exp (-L / 2))) := by
    rw [← integral_exp_half, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_comp_neg (fun s => Real.exp (t / 2) * Real.exp (s / 2))]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.2] at hs
    rw [← Real.exp_add, abs_of_nonpos (by linarith [hs.1])]
    congr 1; ring
  rw [h1, h2]
  have h3 : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by rw [← Real.exp_add]; simp [neg_div]
  have h5 := mul_pos (Real.exp_pos (-(t / 2))) (Real.exp_pos (0 / 2))
  have h6 := mul_pos (Real.exp_pos (t / 2)) (Real.exp_pos (-L / 2))
  linarith

/-- The integral of the rate over the square of the levels. -/
theorem time_bound {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) (hεL : ε * L ≤ 1) :
    ∫ p : ℝ × ℝ, errRate ε p.1 p.2 ∂(volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L)) ≤ 28 := by
  have hc : Continuous fun p : ℝ × ℝ => (ε + 3 * Real.exp (-(p.1 / 2))) * Real.exp (-(|p.1 - p.2| / 2)) := by fun_prop
  have hI {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L)), p ∈ Ioc 0 L ×ˢ Ioc 0 L := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  refine (integral_mono_ae (hI (continuous_errRate ε)) (hI hc) (hae.mono fun p hp => errRate_le hε hp.1.1.le hp.2.1.le)).trans ?_
  rw [integral_prod _ (hI hc)]
  simp only [← intervalIntegral.integral_of_le hL, intervalIntegral.integral_const_mul]
  have c1 : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..L, Real.exp (-(|t - s| / 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have c2 : Continuous fun t : ℝ => ε + 3 * Real.exp (-(t / 2)) := by fun_prop
  calc _ ≤ ∫ t in (0 : ℝ)..L, (ε + 3 * Real.exp (-(t / 2))) * 4 :=
        intervalIntegral.integral_mono_on hL ((c2.mul c1).intervalIntegrable _ _) ((c2.mul continuous_const).intervalIntegrable _ _) fun t ht =>
          mul_le_mul_of_nonneg_left (inner_le ht) (by positivity)
    _ = (ε * L + 3 * (2 * (Real.exp (-0 / 2) - Real.exp (-L / 2)))) * 4 := by
        have h : ∫ t in (0 : ℝ)..L, Real.exp (-(t / 2)) = 2 * (Real.exp (-0 / 2) - Real.exp (-L / 2)) := by
          rw [← integral_exp_half, ← intervalIntegral.integral_comp_neg (fun s => Real.exp (s / 2))]
          simp only [neg_div]
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t : ℝ => 3 * Real.exp (-(t / 2))).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h, smul_eq_mul, sub_zero, mul_comm L]
    _ ≤ 28 := by
        have h1 : Real.exp (-0 / 2) = 1 := by simp
        have h2 := Real.exp_pos (-L / 2)
        rw [h1]
        linarith

end Phi44Eps.Proofs.LowerSquare
