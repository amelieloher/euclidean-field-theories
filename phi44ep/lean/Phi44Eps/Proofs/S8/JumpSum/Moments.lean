module

public import Phi44Eps.Statements.S8.JumpSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of sums of jumps

For the bound in `paper/phi44eps.tex`, lines 2508–2513, a product of weights
`(1 + ‖x‖ / R)^k` dominates the scaled moment of the sum. In the compound
Poisson series, the weight contributes through the integral of its excess
over one. This excess is integrable against the time density `4 / s`.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

private theorem lintegral_jumpSum_product {E : Type*} [MeasurableSpace E]
    (m : Measure E) [IsFiniteMeasure m] {w : E → ℝ≥0∞} (hw : Measurable w) (n : ℕ) :
    (∫⁻ x : Fin n → E, ∏ i, w (x i) ∂(Measure.pi fun _ : Fin n => m)) =
      (∫⁻ x, w x ∂m) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => m)
        (m.prod (Measure.pi fun _ : Fin n => m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => m) 0
    calc
      _ = ∫⁻ p : E × (Fin n → E), w p.1 * (∏ i, w (p.2 i))
            ∂(m.prod (Measure.pi fun _ : Fin n => m)) := by
        rw [he.lintegral_map_equiv (fun p => w p.1 * (∏ i, w (p.2 i))) e]
        exact lintegral_congr fun x => (Fin.prod_univ_succAbove (fun i => w (x i)) 0)
      _ = _ := by
        have hprod : Measurable (fun x : Fin n → E => ∏ i, w (x i)) := by fun_prop
        rw [lintegral_prod_mul hw.aemeasurable hprod.aemeasurable, ih, pow_succ']

private theorem jumpSum_exp_series {a b : ℝ} (hb : 0 ≤ b) :
    (∑' n : ℕ, (ENNReal.ofReal (Real.exp (-a)) / (n.factorial : ℝ≥0∞)) *
      ENNReal.ofReal b ^ n) = ENNReal.ofReal (Real.exp (b - a)) := by
  have hs : Summable (fun n : ℕ => b ^ n / (n.factorial : ℝ)) := by
    simpa only [NormedSpace.expSeries_apply_eq_div] using NormedSpace.expSeries_summable (𝕂 := ℚ) b
  have he : (∑' n : ℕ, b ^ n / (n.factorial : ℝ)) = Real.exp b :=
    congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) b |>.symm.trans
      (congrFun Real.exp_eq_exp_ℝ b).symm
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-a) * (b ^ n / (n.factorial : ℝ))) := by
      apply tsum_congr
      intro n
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow hb, ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl
    _ = ENNReal.ofReal (Real.exp (b - a)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left _),
        tsum_mul_left, he, ← Real.exp_add, add_comm, sub_eq_add_neg]

private theorem lintegral_jumpSum_series {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (m : Measure E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂jumpSumLaw m) =
      ∑' n : ℕ, (ENNReal.ofReal (Real.exp (-(m Set.univ).toReal)) / (n.factorial : ℝ≥0∞)) *
        ∫⁻ x : Fin n → E, f (∑ i, x i) ∂(Measure.pi fun _ : Fin n => m) := by
  rw [jumpSumLaw, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, lintegral_map hf (by fun_prop), smul_eq_mul]

private theorem jumpSum_isProbability {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (m : Measure E) [IsFiniteMeasure m] : IsProbabilityMeasure (jumpSumLaw m) := by
  constructor
  rw [← lintegral_one, lintegral_jumpSum_series m measurable_const]
  simp only [lintegral_one, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_toReal (measure_ne_top m Set.univ), jumpSum_exp_series ENNReal.toReal_nonneg]
  simp

private theorem lintegral_jumpSum_le_exp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (m : Measure E) [IsFiniteMeasure m] {f w : E → ℝ≥0∞} (hf : Measurable f)
    (hw : Measurable w) {D : ℝ} (hD : 0 ≤ D)
    (hw_bound : ∫⁻ x, w x ∂m ≤ m Set.univ + ENNReal.ofReal D)
    (hprod : ∀ (n : ℕ) (x : Fin n → E), f (∑ i, x i) ≤ ∏ i, w (x i)) :
    ∫⁻ y, f y ∂jumpSumLaw m ≤ ENNReal.ofReal (Real.exp D) := by
  have hmass : ENNReal.ofReal (m Set.univ).toReal = m Set.univ :=
    ENNReal.ofReal_toReal (measure_ne_top m Set.univ)
  rw [lintegral_jumpSum_series m hf]
  calc
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal (Real.exp (-(m Set.univ).toReal)) /
        (n.factorial : ℝ≥0∞)) * ENNReal.ofReal ((m Set.univ).toReal + D) ^ n := by
      refine ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl ?_
      refine (lintegral_mono (hprod n)).trans ?_
      rw [lintegral_jumpSum_product m hw, ENNReal.ofReal_add ENNReal.toReal_nonneg hD, hmass]
      exact pow_le_pow_left' hw_bound n
    _ = _ := by
      rw [jumpSum_exp_series (add_nonneg ENNReal.toReal_nonneg hD), add_sub_cancel_left]

private theorem lintegral_jumpIntensity {E : Type*} [MeasurableSpace E]
    {q : ℝ → Measure E} (hq : Measurable q) {t R : ℝ}
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂jumpIntensity q t R) =
      ∫⁻ s in Set.Icc t R, ENNReal.ofReal (4 / s) * ∫⁻ x, f x ∂q s := by
  rw [jumpIntensity, Measure.lintegral_bind hq.aemeasurable hf.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    ((Measure.measurable_lintegral hf).comp hq)

private theorem jumpSum_mass_finite {E : Type*} [MeasurableSpace E] {q : ℝ → Measure E}
    (hq : Measurable q) {t R : ℝ} (ht : 0 < t)
    (hprob : ∀ s ∈ Set.Icc t R, IsProbabilityMeasure (q s))
    {m : Measure E} (hm : m ≤ jumpIntensity q t R) : IsFiniteMeasure m := by
  constructor
  apply lt_of_le_of_lt (hm Set.univ)
  rw [← lintegral_one, lintegral_jumpIntensity hq measurable_const]
  calc
    _ ≤ ∫⁻ _ in Set.Icc t R, ENNReal.ofReal (4 / t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
      let _ := hprob s hs
      rw [lintegral_one, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) ht hs.1)
    _ < ∞ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- On `[0,1]`, the power of the affine function lies below its secant. -/
private theorem jumpSum_pow_secant (k : ℕ) {a v : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hv : 0 ≤ v) :
    (1 + a * v) ^ k ≤ 1 + a * ((1 + v) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + a * v), pow_succ (1 + v)]
    apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
    apply sub_nonneg.mp
    have h : 0 ≤ (1 + v) ^ k - 1 :=
      sub_nonneg.mpr (one_le_pow₀ (by linarith))
    calc
      _ = a * (1 - a) * v * ((1 + v) ^ k - 1) := by ring
      _ ≥ 0 := by positivity

private theorem jumpSum_weight_excess_le (k : ℕ) {r s R : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hsR : s ≤ R) :
    (1 + r / R) ^ k - 1 ≤ ((s / R) * 2 ^ k) * (1 + r ^ k / s ^ k) := by
  have hR : 0 < R := hs.trans_le hsR
  have hratio : r / R = s / R * (r / s) := by
    rw [div_mul_div_comm, mul_comm s r, mul_div_mul_right _ _ hs.ne']
  have hu : 0 ≤ r / s := div_nonneg hr hs.le
  have hpow : (1 + r / s) ^ k ≤ 2 ^ k * (1 + (r / s) ^ k) := by
    by_cases h : r / s ≤ 1
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hu _)))
    · have h' : 1 ≤ r / s := le_of_not_ge h
      calc
        _ ≤ (2 * (r / s)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hc := jumpSum_pow_secant k (div_nonneg hs.le hR.le) ((div_le_one hR).2 hsR) hu
  rw [← hratio] at hc
  rw [← div_pow, mul_assoc]
  exact (sub_le_sub_right hc 1).trans (by
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hpow) (by positivity))

private theorem jumpSum_weight_excess_integral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) {B s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (μ : Measure E) [IsProbabilityMeasure μ] (hi : Integrable (fun x => ‖x‖ ^ k) μ)
    (hB : ∫ x, ‖x‖ ^ k ∂μ ≤ B * s ^ k) :
    (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ / R) ^ k - 1) ∂μ) ≤
      ENNReal.ofReal (s / R * (2 ^ k * (1 + max B 0))) := by
  have hR : 0 < R := hs.trans_le hsR
  have hs_pow : 0 < s ^ k := pow_pos hs _
  have hcoef : 0 ≤ s / R * 2 ^ k := by positivity
  have hbound : (∫ x, ‖x‖ ^ k ∂μ) / s ^ k ≤ max B 0 :=
    (div_le_iff₀ hs_pow).2 (hB.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pow.le))
  have hi' : Integrable (fun x => ‖x‖ ^ k / s ^ k) μ := hi.div_const _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((s / R * 2 ^ k) * (1 + ‖x‖ ^ k / s ^ k)) ∂μ :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal
        (jumpSum_weight_excess_le k (norm_nonneg x) hs hsR)
    _ = ENNReal.ofReal ((s / R * 2 ^ k) * (1 + (∫ x, ‖x‖ ^ k ∂μ) / s ^ k)) := by
      have hi'' : Integrable (fun x => 1 + ‖x‖ ^ k / s ^ k) μ :=
        (integrable_const (1 : ℝ)).add hi'
      rw [← ofReal_integral_eq_lintegral_ofReal (hi''.const_mul _)
        (ae_of_all _ fun x => mul_nonneg hcoef (by positivity))]
      rw [integral_const_mul, integral_add (integrable_const _) hi', integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_div]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add_right hbound 1) hcoef)

private theorem jumpSum_weight_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) (B : ℝ) {t R : ℝ} (ht : 0 < t)
    (htR : t ≤ R) {q : ℝ → Measure E} (hq : Measurable q)
    (hq_bound : ∀ s ∈ Set.Icc t R, IsProbabilityMeasure (q s) ∧
      Integrable (fun x => ‖x‖ ^ k) (q s) ∧ ∫ x, ‖x‖ ^ k ∂q s ≤ B * s ^ k)
    {m : Measure E} (hm : m ≤ jumpIntensity q t R) :
    (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ / R) ^ k) ∂m) ≤
      m Set.univ + ENNReal.ofReal (4 * (2 ^ k * (1 + max B 0))) := by
  have hR : 0 < R := ht.trans_le htR
  let c : ℝ := 2 ^ k * (1 + max B 0)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let d : E → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 + ‖x‖ / R) ^ k - 1)
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hd_bound : ∫⁻ x, d x ∂m ≤ ENNReal.ofReal (4 * c) := by
    apply (lintegral_mono' hm le_rfl).trans
    rw [lintegral_jumpIntensity hq hd]
    calc
      _ ≤ ∫⁻ _ in Set.Icc t R, ENNReal.ofReal (4 * c / R) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
        have hs' : 0 < s := ht.trans_le hs.1
        obtain ⟨hprob, hi, hB⟩ := hq_bound s hs
        let _ := hprob
        calc
          _ ≤ ENNReal.ofReal (4 / s) * ENNReal.ofReal (s / R * c) :=
            mul_le_mul' le_rfl (jumpSum_weight_excess_integral k hs' hs.2 (q s) hi hB)
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← mul_assoc, div_mul_div_cancel₀ hs'.ne', div_mul_eq_mul_div]
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          4 * c / R * (R - t) ≤ 4 * c / R * R :=
            mul_le_mul_of_nonneg_left (sub_le_self _ ht.le) (by positivity)
          _ = _ := div_mul_cancel₀ _ hR.ne'
  have heq : ∀ x : E, ENNReal.ofReal ((1 + ‖x‖ / R) ^ k) = 1 + d x := by
    intro x
    have h : 1 ≤ (1 + ‖x‖ / R) ^ k :=
      one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (norm_nonneg x) hR.le))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr h)]
    congr 1
    ring
  simp_rw [heq]
  rw [lintegral_add_left measurable_const, lintegral_one]
  exact add_le_add_right hd_bound _

private theorem jumpSum_one_add_sum_le_prod {ι : Type*} (I : Finset ι) {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) : 1 + ∑ i ∈ I, a i ≤ ∏ i ∈ I, (1 + a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ (1 + a i) * (1 + ∑ j ∈ I, a j) := by
        have hsum : 0 ≤ ∑ j ∈ I, a j := Finset.sum_nonneg fun j _ => ha j
        nlinarith only [mul_nonneg (ha i) hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (ha i))

private theorem jumpSum_moment_product {E : Type*} [NormedAddCommGroup E]
    (k : ℕ) {R : ℝ} (hR : 0 < R) (n : ℕ) (x : Fin n → E) :
    ENNReal.ofReal ((‖∑ i, x i‖ / R) ^ k) ≤
      ∏ i, ENNReal.ofReal ((1 + ‖x i‖ / R) ^ k) := by
  have ha (i : Fin n) : 0 ≤ ‖x i‖ / R := div_nonneg (norm_nonneg _) hR.le
  have hs : ‖∑ i, x i‖ / R ≤ ∑ i, ‖x i‖ / R := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) hR.le
  have h := hs.trans ((le_add_of_nonneg_left zero_le_one).trans
    (jumpSum_one_add_sum_le_prod Finset.univ ha))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h _)

/-- The jump moment estimate of `paper/phi44eps.tex`, lines 2508–2513. -/
public theorem jumpSumMoments : JumpSumMoments.Stmt := by
  intro k B
  let D : ℝ := 4 * (2 ^ k * (1 + max B 0))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.exp D, ?_⟩
  intro E _ _ _ _ q t R ht htR hq hq_bound m hm
  let _ := jumpSum_mass_finite hq ht (fun s hs => (hq_bound s hs).1) hm
  have hR : 0 < R := ht.trans_le htR
  let f : E → ℝ := fun x => (‖x‖ / R) ^ k
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hf_nonneg (x : E) : 0 ≤ f x := by dsimp [f]; positivity
  have hf_bound : ∫⁻ y, ENNReal.ofReal (f y) ∂jumpSumLaw m ≤ ENNReal.ofReal (Real.exp D) :=
    lintegral_jumpSum_le_exp m hf.ennreal_ofReal (by fun_prop) hD
      (jumpSum_weight_bound k B ht htR hq hq_bound hm) (jumpSum_moment_product k hR)
  have hf_int : Integrable f (jumpSumLaw m) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)] using
      (hf_bound.trans_lt ENNReal.ofReal_lt_top)
  have hmoment : (fun y : E => ‖y‖ ^ k) = fun y => f y * R ^ k := by
    ext y
    dsimp [f]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  refine ⟨jumpSum_isProbability m, hmoment ▸ hf_int.mul_const _, ?_⟩
  rw [hmoment, integral_mul_const, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg)
    hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg D)] using
    mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_bound) (by positivity)

end Phi44Eps.Proofs
