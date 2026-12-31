module

public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Polynomial moment bounds from exponential moments of the posterior.
The base mass and Laplace integrals in opposite directions bound the
normaliser from below.
-/

open Filter MeasureTheory Set Finset

namespace Phi44.Proofs

/-- The Laplace integrals in opposite directions have product at least
the square of the mass of the base measure. -/
public theorem flowDiff_normalizers_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {V : X → ℝ} (hV : Measurable V)
    (hi : Integrable (fun x => Real.exp (V x)) μ)
    (hin : Integrable (fun x => Real.exp (-V x)) μ) :
    (μ.real univ) ^ 2 ≤ (∫ x, Real.exp (V x) ∂μ) * (∫ x, Real.exp (-V x) ∂μ) := by
  let f (x : X) := Real.exp (V x / 2)
  let g (x : X) := Real.exp (-V x / 2)
  have he (v : ℝ) : Real.exp (v / 2) ^ 2 = Real.exp v := by
    rw [pow_two, ← Real.exp_add, show v / 2 + v / 2 = v by ring]
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq (by unfold f; fun_prop)).2 (by
    simp_rw [f, he]
    exact hi)
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq (by unfold g; fun_prop)).2 (by
    simp_rw [g, he]
    exact hin)
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg h2
    (ae_of_all _ fun x => (Real.exp_pos _ : 0 < f x).le)
    (ae_of_all _ fun x => (Real.exp_pos _ : 0 < g x).le)
    (by convert hf using 1; norm_num) (by convert hg using 1; norm_num)
  have hfg (x : X) : f x * g x = 1 := by
    unfold f g
    rw [← Real.exp_add, show V x / 2 + -V x / 2 = 0 by ring, Real.exp_zero]
  have hform : μ.real univ ≤ Real.sqrt (∫ x, Real.exp (V x) ∂μ) *
      Real.sqrt (∫ x, Real.exp (-V x) ∂μ) := by
    simpa only [hfg, integral_const, smul_eq_mul, mul_one, Real.rpow_two, f, g, he,
      ← Real.sqrt_eq_rpow] using h
  have hn := integral_nonneg (μ := μ) fun x => (Real.exp_pos (V x)).le
  have hnn := integral_nonneg (μ := μ) fun x => (Real.exp_pos (-V x)).le
  have hh := pow_le_pow_left₀ (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg) hform 2
  rwa [mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hnn] at hh

/-- A bound on the logarithm of an exponential moment yields polynomial
bounds on ordinary moments. -/
public theorem flowDiff_moment_of_exponential {X : Type*} [MeasurableSpace X]
    {η : Measure X} [IsProbabilityMeasure η] {U : X → ℝ}
    (hu : Measurable U) (hu₀ : ∀ x, 0 ≤ U x) {R : ℝ} (hR : 0 ≤ R)
    (hi : Integrable (fun x => Real.exp (U x)) η)
    (hZ : ∫ x, Real.exp (U x) ∂η ≤ Real.exp R) (n : ℕ) :
    Integrable (fun x => U x ^ n) η ∧
      (∫ x, U x ^ n ∂η) ≤ (2 * R) ^ n + 2 ^ n * (n.factorial : ℝ) := by
  let c : ℝ := 2 ^ n * (n.factorial : ℝ)
  let d : ℝ := c * Real.exp (-R)
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := mul_nonneg hc (Real.exp_pos _).le
  have hpt (x : X) : U x ^ n ≤ (2 * R) ^ n + d * Real.exp (U x) := by
    by_cases h : U x ≤ 2 * R
    · exact (pow_le_pow_left₀ (hu₀ x) h n).trans
        (le_add_of_nonneg_right (mul_nonneg hd (Real.exp_pos _).le))
    · have h' : U x / 2 ≤ -R + U x := by linarith [lt_of_not_ge h]
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hp := (div_le_iff₀ hfac).mp
        (Real.pow_div_factorial_le_exp (U x / 2) (by linarith [hu₀ x]) n)
      have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ (2 : ℝ) ^ n by positivity)
      rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (show (2 : ℝ) ^ n ≠ 0 by positivity)] at hp'
      apply hp'.trans
      rw [show (2 : ℝ) ^ n * Real.exp (U x / 2) * n.factorial = c * Real.exp (U x / 2) by
        unfold c; ring]
      have he : d * Real.exp (U x) = c * Real.exp (-R + U x) := by
        unfold d
        rw [mul_assoc, ← Real.exp_add]
      rw [he]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h') hc).trans
        (le_add_of_nonneg_left (pow_nonneg (by positivity) _))
  have hmajor := (integrable_const ((2 * R) ^ n)).add (hi.const_mul d)
  have hUn : Integrable (fun x => U x ^ n) η :=
    hmajor.mono' (hu.pow_const n).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (hu₀ x) _)]
      exact hpt x)
  refine ⟨hUn, (integral_mono hUn hmajor hpt).trans ?_⟩
  change (∫ x, (2 * R) ^ n + d * Real.exp (U x) ∂η) ≤ _
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change (2 * R) ^ n + d * (∫ x, Real.exp (U x) ∂η) ≤ _
  have hh := mul_le_mul_of_nonneg_left hZ hd
  have he : d * Real.exp R = c := by
    rw [show d = c * Real.exp (-R) from rfl, mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]
  rw [he] at hh
  exact add_le_add_right hh _

/-- The moments of the absolute sum of finitely many observables under a
posterior tilt are bounded by a polynomial in a common log-Laplace bound
at the corners of a box. -/
public theorem flowDiff_tilted_moment_of_box {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] {V : X → ℝ} (hV : Measurable V)
    (Y : I → X → ℝ) (hY : ∀ i, Measurable (Y i))
    (hi : Integrable (fun x => Real.exp (V x)) μ)
    (hin : Integrable (fun x => Real.exp (-V x)) μ)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∫ x, Real.exp (-V x) ∂μ ≤ Real.exp K)
    (hcorner : ∀ s : I → Bool,
      let W := fun x => Real.exp (V x + ∑ i, (if s i then 1 else -1) * Y i x)
      Integrable W μ ∧ (∫ x, W x ∂μ) ≤ Real.exp K) (n : ℕ) :
    let U := fun x => ∑ i, |Y i x|
    let R := 2 * K + |Real.log (Fintype.card (I → Bool) / (μ.real univ) ^ 2)|
    Integrable (fun x => U x ^ n) (μ.tilted V) ∧
      (∫ x, U x ^ n ∂(μ.tilted V)) ≤ (2 * R) ^ n + 2 ^ n * (n.factorial : ℝ) := by
  classical
  let U (x : X) := ∑ i, |Y i x|
  let R : ℝ := 2 * K + |Real.log (Fintype.card (I → Bool) / (μ.real univ) ^ 2)|
  let W (s : I → Bool) (x : X) := Real.exp (V x + ∑ i, (if s i then 1 else -1) * Y i x)
  have hU : Measurable U := by unfold U; fun_prop
  have hc : Integrable (fun x => ∑ s, W s x) μ :=
    integrable_finsetSum _ (fun s _ => (hcorner s).1)
  have hpt (x : X) : Real.exp (V x + U x) ≤ ∑ s, W s x := by
    let s (i : I) := decide (0 ≤ Y i x)
    have hh : Real.exp (V x + U x) = W s x := by
      unfold U W
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 ≤ Y i x
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (lt_of_not_ge h)]
    rw [hh]
    exact single_le_sum (fun s _ => (Real.exp_pos _ : 0 < W s x).le) (mem_univ s)
  have hsum : Integrable (fun x => Real.exp (V x + U x)) μ :=
    hc.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpt x)
  let Z := ∫ x, Real.exp (V x) ∂μ
  have hZ : 0 < Z := integral_exp_pos hi
  have hZn := flowDiff_normalizers_mul hV hi hin
  have hM : 0 < μ.real univ := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (measure_ne_top _ _)
  have hdiv : ((μ.real univ) ^ 2) / Real.exp K ≤ Z := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    exact hZn.trans (mul_le_mul_of_nonneg_left hb hZ.le)
  have hP : IsProbabilityMeasure (μ.tilted V) := isProbabilityMeasure_tilted hi
  have hInt : Integrable (fun x => Real.exp (U x)) (μ.tilted V) := by
    rw [integrable_tilted_iff hi]
    simpa only [smul_eq_mul, ← Real.exp_add] using hsum
  refine flowDiff_moment_of_exponential hU (fun x => sum_nonneg fun _ _ => abs_nonneg _)
    (add_nonneg (mul_nonneg (by norm_num) hK) (abs_nonneg _)) hInt ?_ n
  let c : ℝ := Fintype.card (I → Bool)
  have hcard : 0 < c := by
    change 0 < (Fintype.card (I → Bool) : ℝ)
    exact_mod_cast Fintype.card_pos (α := I → Bool)
  have hnum : (∫ x, Real.exp (V x + U x) ∂μ) ≤ c * Real.exp K := by
    refine (integral_mono hsum hc hpt).trans ?_
    rw [integral_finsetSum _ (fun s _ => (hcorner s).1)]
    calc
      _ ≤ ∑ _s : I → Bool, Real.exp K := sum_le_sum fun s _ => (hcorner s).2
      _ = _ := by simp only [c, sum_const, card_univ, nsmul_eq_mul]
  rw [integral_exp_tilted]
  change (∫ x, Real.exp (V x + U x) ∂μ) / Z ≤ Real.exp R
  calc
    _ ≤ (c * Real.exp K) / Z := (div_le_div_iff_of_pos_right hZ).2 hnum
    _ ≤ (c * Real.exp K) / ((μ.real univ) ^ 2 / Real.exp K) :=
      div_le_div_of_nonneg_left (mul_nonneg hcard.le (Real.exp_pos _).le)
        (div_pos (pow_pos hM _) (Real.exp_pos _)) hdiv
    _ = Real.exp (2 * K + Real.log (c / (μ.real univ) ^ 2)) := by
      rw [Real.exp_add, Real.exp_log (div_pos hcard (pow_pos hM _)), two_mul, Real.exp_add, div_div_eq_mul_div]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (add_le_add_right (le_abs_self _) _)

end Phi44.Proofs
