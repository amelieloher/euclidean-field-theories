module

public import Phi44Eps.Statements.Foundations.FndA.Hankel
import Phi44Eps.Proofs.Foundations.Hankel.Moment
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Complex powers of a symmetric contraction

Target `symmetricContractionPowers : Phi44Eps.SymmetricContractionPowers.Stmt` (survey row A2; paper `paper/phi44eps.tex`, lines 4119-4141, the proof of Lemma 11.6).

* `measure_eq_of_moments`: moments determine finite measures on `[0,1]`.
* `power μ w = ∫_{(0,1]} t^w dμ`: holomorphic for `Re w > 0`, equal to the moment at the integers `j ≥ 1`, and bounded by `μ([0,1])`.
* `exists_measure`: `B(c,S^nc)` is the `n`-th moment of a measure `μ_c` on `[0,1]`, by `hankelMoment`.
* The function is `F = (power μ_{a+b} - power μ_{a-b})/4`. For `x > 0` the moments give `x(μ_{a+b} - μ_{a-b}) = μ_{xa+b} - μ_{xa-b}`. So
  `x|F(w)| ≤ (B(xa+b,xa+b) + B(xa-b,xa-b))/4 = (x²B(a,a) + B(b,b))/2` for all `x > 0`, and the discriminant gives the bound. This replaces the inequality
  `|μ_{a,b}(E)|² ≤ μ_a(E)μ_b(E)` for Borel sets.
-/

noncomputable section

open MeasureTheory Set Finset ProbabilityTheory

namespace Phi44Eps.Proofs.Hankel

/-- Continuous functions are integrable for a finite measure on `[0,1]`. -/
theorem integrable_of_continuous {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C ((ae_iff.2 hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1).mono hC)

theorem integral_polynomial_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ (Icc 0 1)ᶜ = 0) (hν : ν (Icc 0 1)ᶜ = 0)
    (h : ∀ n : ℕ, ∫ t, t ^ n ∂μ = ∫ t, t ^ n ∂ν) (p : Polynomial ℝ) : ∫ t, p.eval t ∂μ = ∫ t, p.eval t ∂ν := by
  simp only [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ fun i _ => integrable_of_continuous hμ (by fun_prop), integral_finsetSum _ fun i _ => integrable_of_continuous hν (by fun_prop)]
  simp only [integral_const_mul, h]

/-- Moments determine finite measures on `[0,1]`. -/
theorem measure_eq_of_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ (Icc 0 1)ᶜ = 0) (hν : ν (Icc 0 1)ᶜ = 0)
    (h : ∀ n : ℕ, ∫ t, t ^ n ∂μ = ∫ t, t ^ n ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have key : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → ρ (Icc 0 1)ᶜ = 0 → ∀ (p : Polynomial ℝ) (ε : ℝ), (∀ t ∈ Icc (0 : ℝ) 1, |p.eval t - f t| < ε) →
      |∫ t, p.eval t ∂ρ - ∫ t, f t ∂ρ| ≤ ε * ρ.real univ := by
    intro ρ _ hρ p ε hp
    rw [← integral_sub (integrable_of_continuous hρ p.continuous) (integrable_of_continuous hρ f.continuous), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const ((ae_iff.2 hρ : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1).mono fun t ht => (hp t ht).le)
  refine eq_of_abs_sub_le_all fun δ hδ => ?_
  set M := μ.real univ + ν.real univ + 1 with hM
  have hμ0 : 0 ≤ μ.real univ := measureReal_nonneg
  have hν0 : 0 ≤ ν.real univ := measureReal_nonneg
  have hMpos : 0 < M := by linarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn (δ / M) (div_pos hδ hMpos)
  have h1 := abs_le.1 (key μ inferInstance hμ p _ hp)
  have h2 := abs_le.1 (key ν inferInstance hν p _ hp)
  rw [integral_polynomial_eq hμ hν h p] at h1
  have h3 : δ / M * μ.real univ + δ / M * ν.real univ ≤ δ := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hMpos]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `∫_{(0,∞)} t^w dμ`, as an exponential moment of `log t`. -/
def power (μ : Measure ℝ) (w : ℂ) : ℂ := complexMGF Real.log (μ.restrict (Ioi 0)) w

theorem ae_mem_Ioc {μ : Measure ℝ} (hμ : μ (Icc 0 1)ᶜ = 0) : ∀ᵐ t ∂μ.restrict (Ioi 0), 0 < t ∧ t ≤ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (ae_iff.2 hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)] with t h0 h1 using ⟨h0, h1.2⟩

theorem norm_exp_le {t : ℝ} (ht : 0 < t ∧ t ≤ 1) {w : ℂ} (hw : 0 < w.re) : ‖Complex.exp (w * Real.log t)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hw.le (Real.log_nonpos ht.1.le ht.2))

theorem integrable_exp {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun t : ℝ => Complex.exp (w * Real.log t)) (μ.restrict (Ioi 0)) :=
  Integrable.of_bound (by fun_prop) 1 ((ae_mem_Ioc hμ).mono fun _ ht => norm_exp_le ht hw)

theorem differentiableOn_power {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0) : DifferentiableOn ℂ (power μ) {w | 0 < w.re} := by
  refine differentiableOn_complexMGF.mono fun w hw => ?_
  refine interior_maximal (s := integrableExpSet Real.log (μ.restrict (Ioi 0))) (t := Ioi 0) (fun x hx => ?_) isOpen_Ioi hw
  have := (integrable_exp hμ (w := (x : ℂ)) (by simpa using hx)).re
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  change (Complex.exp (x * Real.log t)).re = Real.exp (x * Real.log t)
  rw [← Complex.ofReal_mul, Complex.exp_ofReal_re]

theorem power_natCast {μ : Measure ℝ} (hμ : μ (Icc 0 1)ᶜ = 0) {j : ℕ} (hj : 1 ≤ j) : power μ j = (∫ t, t ^ j ∂μ : ℝ) := by
  have h1 : power μ j = ∫ t in Ioi 0, ((t ^ j : ℝ) : ℂ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log ht, Complex.ofReal_pow]
  rw [h1, integral_complex_ofReal]
  congr 1
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [(ae_iff.2 hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)] with t ht h0
  rw [le_antisymm (not_lt.1 h0) ht.1, zero_pow (by omega)]

theorem norm_power_le {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0) {w : ℂ} (hw : 0 < w.re) : ‖power μ w‖ ≤ ∫ t, t ^ 0 ∂μ := by
  have h := norm_integral_le_of_norm_le_const ((ae_mem_Ioc hμ).mono fun _ ht => norm_exp_le ht hw)
  refine h.trans ?_
  simp only [one_mul, pow_zero, integral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)

theorem power_add {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ (Icc 0 1)ᶜ = 0) (hν : ν (Icc 0 1)ᶜ = 0) {w : ℂ} (hw : 0 < w.re) :
    power (μ + ν) w = power μ w + power ν w := by
  unfold power complexMGF
  rw [Measure.restrict_add]
  exact integral_add_measure (integrable_exp hμ hw) (integrable_exp hν hw)

theorem power_smul (x : NNReal) (μ : Measure ℝ) (w : ℂ) : power (x • μ) w = (x : ℝ) * power μ w := by
  unfold power complexMGF
  rw [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

section Form

variable {V : Type} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V} {S : V →ₗ[ℝ] V}

theorem form_pow (hS : ∀ a b, B (S a) b = B a (S b)) (i : ℕ) (a b : V) : B ((S ^ i) a) b = B a ((S ^ i) b) := by
  induction i generalizing a b with
  | zero => rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, hS, ih, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']

theorem form_sum (hS : ∀ a b, B (S a) b = B a (S b)) (k : ℕ) (c : V) {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * x j * B c ((S ^ ((i : ℕ) + j + k)) c) = B (∑ i, x i • (S ^ (i : ℕ)) c) ((S ^ k) (∑ i, x i • (S ^ (i : ℕ)) c)) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [form_pow hS, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_right_comm (j : ℕ) k i]
  ring

/-- `B(c,S^nc)` is the `n`-th moment of a finite measure on `[0,1]`. -/
theorem exists_measure (hB : ∀ a b, B a b = B b a) (h0 : ∀ a, 0 ≤ B a a) (hS : ∀ a b, B (S a) b = B a (S b)) (h1 : ∀ a, 0 ≤ B a (S a))
    (hbd : ∀ a, ∃ C : ℝ, ∀ k : ℕ, B ((S ^ k) a) ((S ^ k) a) ≤ C) (c : V) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧ ∀ n : ℕ, ∫ t, t ^ n ∂μ = B c ((S ^ n) c) := by
  refine hankelMoment (fun n => B c ((S ^ n) c)) ?_ (fun n x => ?_) (fun n x => ?_)
  · obtain ⟨C, hC⟩ := hbd c
    refine ⟨B c c + C, fun n => ?_⟩
    have hp := h0 (c + (S ^ n) c)
    have hm := h0 (c - (S ^ n) c)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB ((S ^ n) c) c] at hp hm
    rw [abs_le]
    constructor <;> linarith [hC n, h0 c, h0 ((S ^ n) c)]
  · exact (h0 _).trans_eq (form_sum hS 0 c x).symm
  · refine (h1 (∑ i, x i • (S ^ (i : ℕ)) c)).trans_eq ?_
    have := (form_sum hS 1 c x).symm
    rwa [pow_one] at this

end Form

end Phi44Eps.Proofs.Hankel

namespace Phi44Eps.Proofs

open Hankel

/-- **Complex powers of the shift** (survey row A2; paper lines 4119-4141). -/
public theorem symmetricContractionPowers : Phi44Eps.SymmetricContractionPowers.Stmt := by
  intro V _ _ B S hB h0 hS h1 hbd a b
  choose μ hfin hsupp hmom using exists_measure hB h0 hS h1 hbd
  have hBS : ∀ (n : ℕ) (u v : V), B u ((S ^ n) v) = B v ((S ^ n) u) := fun n u v => by rw [← form_pow hS, hB]
  refine ⟨fun w => (power (μ (a + b)) w - power (μ (a - b)) w) / 4,
    ((differentiableOn_power (hsupp _)).sub (differentiableOn_power (hsupp _))).div_const _, fun j hj => ?_, fun w hw => ?_⟩
  · simp only [power_natCast (hsupp _) hj, hmom]
    rw [← Complex.ofReal_sub, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
    congr 1
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hBS j b a]
    ring
  · set F := (power (μ (a + b)) w - power (μ (a - b)) w) / 4 with hF
    have key : ∀ x : ℝ, 0 < x → 2 * x * ‖F‖ ≤ x ^ 2 * B a a + B b b := by
      intro x hx
      let y : NNReal := ⟨x, hx.le⟩
      have hs : ∀ c, (y • μ c) (Icc 0 1)ᶜ = 0 := fun c => by rw [Measure.smul_apply, hsupp, smul_zero]
      have hmeas : y • μ (a + b) + μ (x • a - b) = y • μ (a - b) + μ (x • a + b) := by
        refine measure_eq_of_moments ?_ ?_ fun n => ?_
        · rw [Measure.add_apply, hs, hsupp, add_zero]
        · rw [Measure.add_apply, hs, hsupp, add_zero]
        · have hi : ∀ c, Integrable (fun t : ℝ => t ^ n) (μ c) := fun c => integrable_of_continuous (hsupp c) (continuous_pow n)
          have hi' : ∀ c, Integrable (fun t : ℝ => t ^ n) (y • μ c) := fun c => integrable_of_continuous (hs c) (continuous_pow n)
          rw [integral_add_measure (hi' _) (hi _), integral_add_measure (hi' _) (hi _), integral_smul_nnreal_measure, integral_smul_nnreal_measure]
          simp only [hmom, NNReal.smul_def, smul_eq_mul]
          change x * _ + _ = x * _ + _
          simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hBS n b a]
          ring
      have hpow := congrArg (fun ρ => power ρ w) hmeas
      simp only [power_add (hs _) (hsupp _) hw, power_smul] at hpow
      change (x : ℂ) * _ + _ = (x : ℂ) * _ + _ at hpow
      have hxF : (4 * x : ℝ) * F = power (μ (x • a + b)) w - power (μ (x • a - b)) w := by
        rw [hF]
        push_cast
        linear_combination hpow
      have hn := congrArg norm hxF
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
      have hle := norm_sub_le (power (μ (x • a + b)) w) (power (μ (x • a - b)) w)
      have hp := norm_power_le (hsupp (x • a + b)) hw
      have hm := norm_power_le (hsupp (x • a - b)) hw
      rw [hmom, pow_zero, Module.End.one_apply] at hp hm
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hp hm
      linarith
    have hd := discrim_le_zero (a := B a a) (b := -(2 * ‖F‖)) (c := B b b) fun x => by
      rcases lt_or_ge 0 x with hx | hx
      · linarith [key x hx]
      · have h2 : 0 ≤ B a a * (x * x) := mul_nonneg (h0 a) (mul_self_nonneg x)
        have h3 : 0 ≤ -(2 * ‖F‖) * x := mul_nonneg_of_nonpos_of_nonpos (by linarith [norm_nonneg F]) hx
        linarith [h0 b]
    rw [discrim] at hd
    linarith

end Phi44Eps.Proofs
