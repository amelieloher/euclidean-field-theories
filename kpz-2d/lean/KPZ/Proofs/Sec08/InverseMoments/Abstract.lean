module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import KPZ.Proofs.Sec08.InverseMoments.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import KPZ.Proofs.Foundations.Probability.PaleyZygmund
import KPZ.Proofs.Foundations.Gaussian.GaussianTail

/-!
# Inverse moments of a mean-one variable with log-concave quantile

Step 1 of the proof of Lemma 8.4. Let `M > 0` have mean one and
let `P[log M ≤ z] = Φ(g z)` with `g` concave. Then `E[M^{-p}] ≤ C_p E[M²]^{C_p}`.
Paley–Zygmund gives `P[M > 1/2] ≥ 1/(4 E[M²])`, hence `g(-log 2) ≤ b` for
`b = √(2 log(4 E[M²]))`; Markov and the lower Gaussian tail give `g(4b² + 2) ≥ 2b`; the rest is
`exp_moment_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.InverseMoments

private theorem exp_neg_two_lt : Real.exp (-2) < 1 / 4 := by
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos 2) (by norm_num)]
  nlinarith

private theorem one_le_log_four_mul {m : ℝ} (hm : 1 ≤ m) : 1 ≤ Real.log (4 * m) := by
  have h := Real.exp_one_lt_d9
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

private theorem pz_facts {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Ω → ℝ≥0∞} (hM : Measurable M) (hmean : ∫⁻ ω, M ω ∂P = 1)
    (htop : ∫⁻ ω, M ω ^ (2 : ℝ) ∂P ≠ ⊤) :
    1 ≤ (∫⁻ ω, M ω ^ (2 : ℝ) ∂P).toReal ∧
      1 / 4 ≤ (P {ω | 1 / 2 < M ω}).toReal * (∫⁻ ω, M ω ^ (2 : ℝ) ∂P).toReal := by
  have h2 : ∫⁻ ω, M ω ^ 2 ∂P = ∫⁻ ω, M ω ^ (2 : ℝ) ∂P := by
    simp_rw [ENNReal.rpow_two]
  have hpz := Foundations.paleyZygmund Ω P M hM.aemeasurable (by rw [hmean]; exact ENNReal.one_ne_top)
  have a1 := hpz 0 zero_le_one
  have a2 := hpz (1 / 2) (by norm_num)
  rw [hmean, h2] at a1 a2
  have hq : ∀ s : Set Ω, P s ≠ ⊤ := fun s => measure_ne_top P s
  constructor
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top (hq _) htop)
      (a1.trans_eq rfl)
    simp only [tsub_zero, one_pow, one_mul, ENNReal.toReal_mul, ENNReal.toReal_one] at this
    have hp1 : (P {ω | 0 * 1 < M ω}).toReal ≤ 1 := by
      have := prob_le_one (μ := P) (s := {ω | 0 * 1 < M ω})
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have hm0 : 0 ≤ (∫⁻ ω, M ω ^ (2 : ℝ) ∂P).toReal := ENNReal.toReal_nonneg
    nlinarith
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top (hq _) htop) a2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, mul_one] at this
    have e : (1 - (1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
      rw [ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]; norm_num
    rw [e, ENNReal.toReal_one] at this
    simp only [one_pow, mul_one] at this
    linarith

/-- `E[M^{-p}] ≤ C_p E[M²]^{C_p}` for a positive mean-one `M` whose `log` has the distribution
function `Φ ∘ g`, `g` concave. -/
theorem inverse_moment_abstract {p : ℝ} (hp : 0 < p) :
    ∃ Cp : ℝ, 1 ≤ Cp ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : Ω → ℝ≥0∞), Measurable M → ∫⁻ ω, M ω ∂P = 1 → (∀ ω, 0 < M ω) →
      ∀ g : ℝ → ℝ, ConcaveOn ℝ univ g →
      (∀ z, (P {ω | Real.log (M ω).toReal ≤ z}).toReal = cdf (gaussianReal 0 1) (g z)) →
      ∫⁻ ω, M ω ^ (-p) ∂P ≤ ENNReal.ofReal Cp * (∫⁻ ω, M ω ^ (2 : ℝ) ∂P) ^ Cp := by
  set K : ℝ := 7 * p + 25 * p ^ 2 with hKdef
  have hK : 0 < K := by positivity
  set Cp : ℝ := 2 ^ (p + 1) * 4 ^ (2 * K) + 2 * K with hCp
  have hC1 : 2 * K ≤ Cp := by
    have : 0 < (2 : ℝ) ^ (p + 1) * 4 ^ (2 * K) := by positivity
    linarith
  have hCone : 1 ≤ Cp := by
    have h2 : 1 ≤ (2 : ℝ) ^ (p + 1) := Real.one_le_rpow (by norm_num) (by linarith)
    have h4 : 1 ≤ (4 : ℝ) ^ (2 * K) := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hCpos : 0 < Cp := by linarith
  refine ⟨Cp, hCone, ?_⟩
  intro Ω _ P _ M hM hmean hpos g hg hcdf
  by_cases htop : ∫⁻ ω, M ω ^ (2 : ℝ) ∂P = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos hCpos, ENNReal.mul_top (by simpa using hCpos)]
    exact le_top
  obtain ⟨hm1, hq⟩ := pz_facts P hM hmean htop
  set m : ℝ := (∫⁻ ω, M ω ^ (2 : ℝ) ∂P).toReal with hm
  have hm0 : 0 < m := by linarith
  have hV : Measurable fun ω => Real.log (M ω).toReal :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp hM)
  obtain ⟨-, hB, -⟩ := Foundations.gaussianTail
  -- `1 - Φ(g z)` is the tail of `V`
  have hF : ∀ z, 1 - cdf (gaussianReal 0 1) (g z) =
      (P {ω | z < Real.log (M ω).toReal}).toReal := by
    intro z
    have hS : MeasurableSet {ω | Real.log (M ω).toReal ≤ z} := measurableSet_le hV measurable_const
    have := probReal_compl_eq_one_sub (μ := P) hS
    simp only [measureReal_def] at this
    rw [← hcdf z, ← this]
    congr 2
    ext ω; simp
  set b : ℝ := Real.sqrt (2 * Real.log (4 * m)) with hb
  have hlog1 := one_le_log_four_mul hm1
  have hb2 : b ^ 2 = 2 * Real.log (4 * m) := Real.sq_sqrt (by linarith)
  have hb1 : 1 ≤ b := by
    rw [hb]; exact Real.one_le_sqrt.2 (by linarith)
  have hexp : Real.exp (-b ^ 2 / 2) = (4 * m)⁻¹ := by
    rw [hb2, show -(2 * Real.log (4 * m)) / 2 = -Real.log (4 * m) by ring, Real.exp_neg,
      Real.exp_log (by linarith)]
  have hq' : (4 * m)⁻¹ ≤ (P {ω | 1 / 2 < M ω}).toReal := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have hqpos : 0 < (4 * m)⁻¹ := by positivity
  -- first point
  have h1 : g (-Real.log 2) ≤ b := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    have c1 := monotone_cdf (gaussianReal 0 1) hcon.le
    have hsub : {ω | 1 / 2 < M ω} ⊆ {ω | -Real.log 2 < Real.log (M ω).toReal} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      by_cases hfin : M ω = ⊤
      · simp [hfin, Real.log_pos one_lt_two]
      · have hx : (1 : ℝ) / 2 < (M ω).toReal := by
          have e : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
            rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
          exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hfin).1
            (by rw [e]; simpa using hω)
        rw [show -Real.log 2 = Real.log (1 / 2) by simp]
        exact Real.log_lt_log (by norm_num) hx
    have c2 : (P {ω | 1 / 2 < M ω}).toReal ≤
        (P {ω | -Real.log 2 < Real.log (M ω).toReal}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have c3 := (hB b (by linarith)).1
    rw [hexp] at c3
    have c4 := hF (-Real.log 2)
    linarith
  -- second point
  have h2 : 2 * b ≤ g (4 * b ^ 2 + 2) := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    have c1 := monotone_cdf (gaussianReal 0 1) hcon.le
    have c3 := (hB (2 * b) (by linarith)).2
    have c4 := hF (4 * b ^ 2 + 2)
    have hy : 0 < 4 * b ^ 2 + 2 := by positivity
    have hsub : {ω | 4 * b ^ 2 + 2 < Real.log (M ω).toReal} ⊆
        {ω | ENNReal.ofReal (Real.exp (4 * b ^ 2 + 2)) ≤ M ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hx : 0 < (M ω).toReal := by
        by_contra hh
        have h0 : (M ω).toReal = 0 := le_antisymm (not_lt.1 hh) ENNReal.toReal_nonneg
        rw [h0, Real.log_zero] at hω
        linarith
      have hlt := (Real.lt_log_iff_exp_lt hx).1 hω
      have hfin : M ω ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hx).2.ne
      calc ENNReal.ofReal (Real.exp (4 * b ^ 2 + 2)) ≤ ENNReal.ofReal (M ω).toReal :=
            ENNReal.ofReal_le_ofReal hlt.le
        _ = M ω := ENNReal.ofReal_toReal hfin
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P) hM.aemeasurable (ENNReal.ofReal (Real.exp (4 * b ^ 2 + 2)))
    rw [hmean] at hmk
    have hmk1 : ENNReal.ofReal (Real.exp (4 * b ^ 2 + 2)) *
        P {ω | 4 * b ^ 2 + 2 < Real.log (M ω).toReal} ≤ 1 :=
      le_trans (by gcongr) hmk
    have hmk2 := ENNReal.toReal_mono ENNReal.one_ne_top hmk1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at hmk2
    have hmk3 : (P {ω | 4 * b ^ 2 + 2 < Real.log (M ω).toReal}).toReal ≤
        Real.exp (-(4 * b ^ 2 + 2)) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have e : Real.exp (-(2 * b) ^ 2) = Real.exp (-(4 * b ^ 2 + 2)) * Real.exp 2 := by
      rw [← Real.exp_add]; congr 1; ring
    have := exp_neg_two_lt
    have hp0 := Real.exp_pos (-(4 * b ^ 2 + 2))
    have e2 : Real.exp (-(4 * b ^ 2 + 2)) = Real.exp (-(2 * b) ^ 2) * Real.exp (-2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp1 := Real.exp_pos (-(2 * b) ^ 2)
    nlinarith
  have hmom := exp_moment_le P hV.aemeasurable hg hcdf hb1 h1 h2 hp
  have hconv : ∫⁻ ω, M ω ^ (-p) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * Real.log (M ω).toReal)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top hM (by rw [hmean]; exact ENNReal.one_ne_top)] with ω hω
    have hx : 0 < (M ω).toReal := ENNReal.toReal_pos (hpos ω).ne' hω.ne
    conv_lhs => rw [← ENNReal.ofReal_toReal hω.ne]
    rw [ENNReal.ofReal_rpow_of_pos hx, Real.rpow_def_of_pos hx]
    congr 2; ring
  have hm2 : (∫⁻ ω, M ω ^ (2 : ℝ) ∂P) ^ Cp = ENNReal.ofReal (m ^ Cp) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hm0.le hCpos.le, hm, ENNReal.ofReal_toReal htop]
  rw [hconv, hm2, ← ENNReal.ofReal_mul hCpos.le]
  refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : Real.exp (K * b ^ 2) = 4 ^ (2 * K) * m ^ (2 * K) := by
    rw [hb2, show K * (2 * Real.log (4 * m)) = Real.log (4 * m) * (2 * K) by ring,
      ← Real.rpow_def_of_pos (by linarith), Real.mul_rpow (by norm_num) hm0.le]
  have e2 : m ^ (2 * K) ≤ m ^ Cp := Real.rpow_le_rpow_of_exponent_le hm1 hC1
  have e3 : (2 : ℝ) ^ (p + 1) * 4 ^ (2 * K) ≤ Cp := by linarith
  have e4 : 0 < (2 : ℝ) ^ (p + 1) := by positivity
  have e5 : 0 < (4 : ℝ) ^ (2 * K) := by positivity
  have e6 : 0 < m ^ (2 * K) := by positivity
  calc 2 ^ (p + 1) * Real.exp (K * b ^ 2) = 2 ^ (p + 1) * 4 ^ (2 * K) * m ^ (2 * K) := by
        rw [e1]; ring
    _ ≤ Cp * m ^ Cp := mul_le_mul e3 e2 e6.le hCpos.le

end KPZ.InverseMoments
