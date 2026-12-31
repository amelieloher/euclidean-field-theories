module

public import Phi44.Statements.Foundations.S8b.FlowDomain
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith

/-!
A polynomially bounded third derivative fits the exponential envelope
of lines 2189–2191. Polynomially bounded Hessian entries are integrable
under the Gaussian reference.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

private theorem poly_to_exp (v : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    (1 + v ^ 2) ^ n ≤ ((2 * n).factorial : ℝ) * Real.exp 1 * Real.exp v := by
  calc
    _ ≤ ((1 + v) ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith only [hv]) _
    _ = (1 + v) ^ (2 * n) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      have hp := Real.pow_div_factorial_le_exp (1 + v) (by positivity) (2 * n)
      have hd : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
      rw [Real.exp_add] at hp
      exact ((div_le_iff₀ hd).mp hp).trans_eq (by ring)

private theorem fieldExp_integrable {N b : ℕ} [NeZero N] [NeZero b] (m : ℕ) (ν t : ℝ) :
    Integrable (fun φ => Real.exp ‖φ‖) (refLaw b m N ν t) := by
  let μ := refLaw b m N ν t
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite N => ℝ)
  let _ : IsGaussian μ := by
    change IsGaussian ((multivariateGaussian 0 (refCov b m N ν t)).map e)
    infer_instance
  obtain ⟨c, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq μ
  refine (hi.const_mul (Real.exp (1 / (4 * c)))).mono' (by fun_prop) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have h := mul_nonneg hc.le (sq_nonneg (‖φ‖ - 1 / (2 * c)))
  field_simp [hc.ne'] at h ⊢
  nlinarith only [h]

/-- Every continuous field observable of polynomial growth is integrable
under the finite Gaussian reference law. -/
public theorem flowDiff_ref_integrable_of_poly {b N : ℕ} [NeZero b] [NeZero N]
    (m : ℕ) (ν t : ℝ) {F : TorusField N → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (h : ∀ φ, |F φ| ≤ B * (1 + ‖φ‖ ^ 2) ^ n) :
    Integrable F (refLaw b m N ν t) := by
  refine ((fieldExp_integrable m ν t).const_mul (B * (2 * n).factorial * Real.exp 1)).mono'
    hF.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs]
  exact (h φ).trans ((mul_le_mul_of_nonneg_left (poly_to_exp ‖φ‖ (norm_nonneg _) n) hB).trans_eq
    (by ring))

private theorem expNorm_le_envGrowth {N : ℕ} [NeZero N] (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (φ : TorusField N) (xs : Fin k → TorusSite N),
      Real.exp ‖φ‖ ≤ B * envGrowth r 1 xs φ := by
  let d := ∑ x : TorusSite N, torusDist 0 x
  have hd (x : TorusSite N) : torusDist 0 x ≤ d :=
    single_le_sum (f := torusDist 0) (fun _ _ => Real.sqrt_nonneg _) (mem_univ x)
  let B := Real.exp (r * (k + 1) * d)
  refine ⟨B, Real.exp_pos _, fun φ xs => ?_⟩
  have hmax : Real.exp ‖φ‖ ≤ ∑ y, Real.exp |φ y| := by
    have hpos : 0 < ∑ y, Real.exp |φ y| :=
      sum_pos (fun _ _ => Real.exp_pos _) ⟨0, mem_univ _⟩
    rw [← Real.exp_log hpos, Real.exp_le_exp]
    have hn (y : TorusSite N) : ‖φ y‖ ≤ Real.log (∑ z, Real.exp |φ z|) := by
      rw [Real.norm_eq_abs, Real.le_log_iff_exp_le hpos]
      exact single_le_sum (f := fun z => Real.exp |φ z|) (fun _ _ => Real.exp_nonneg _) (mem_univ y)
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg (φ 0)).trans (hn 0))).2 hn
  refine hmax.trans ?_
  unfold envGrowth
  rw [mul_sum]
  have hzero : (∑ y, Real.exp |φ y|) ≤
      B * ((1 : TorusField N) 0 * Real.exp (-r * ∑ i, torusDist 0 (xs i)) *
        ∑ y, Real.exp (-r * torusDist 0 y + |φ y|)) := by
    rw [Pi.one_apply, one_mul, ← mul_assoc, mul_sum]
    apply sum_le_sum
    intro y _
    unfold B
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have htot : (∑ i, torusDist 0 (xs i)) ≤ (k : ℝ) * d := by
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => hd (xs i))
    have hh := mul_le_mul_of_nonneg_left (add_le_add htot (hd y)) hr
    nlinarith only [hh]
  refine hzero.trans (single_le_sum (f := fun x => B * ((1 : TorusField N) x *
    Real.exp (-r * ∑ i, torusDist x (xs i)) * ∑ y, Real.exp (-r * torusDist x y + |φ y|)))
    (fun x _ => by
      rw [Pi.one_apply, one_mul]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _)
        (sum_nonneg fun _ _ => Real.exp_nonneg _))) (mem_univ 0))

/-- The two bounds in the derivative remainder follow from polynomial
growth and the reference-domain conditions. -/
public theorem flowDiff_remainder_of_poly {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ)
    {r ν t : ℝ} (hr : 0 ≤ r) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : 0 < t)
    (hC : (refCov b m N ν t).PosDef) (hT : 0 < matrixTotal (refInvDerivT b m N ν t))
    {F : TorusField N → ℝ} (hF : ContDiff ℝ 3 F)
    {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (p₂ p₃ : ℕ)
    (hg₂ : ∀ φ xs, |derivEntry 2 F φ xs| ≤ B₂ * (1 + ‖φ‖ ^ 2) ^ p₂)
    (hg₃ : ∀ φ xs, |derivEntry 3 F φ xs| ≤ B₃ * (1 + ‖φ‖ ^ 2) ^ p₃) :
    ∃ ε : ℝ, DerivRemainderLE b m N r ν t F ε := by
  have hi (x y : TorusSite N) : Integrable (fun φ => hessian F φ x y) (refLaw b m N ν t) := by
    let v : Fin 2 → TorusField N := fun i => Pi.single (![x, y] i) 1
    have hc : Continuous (fun φ => hessian F φ x y) :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ v).continuous.comp
        (hF.continuous_iteratedFDeriv (by norm_num))
    exact flowDiff_ref_integrable_of_poly m ν t hc hB₂ p₂ (fun φ => hg₂ φ ![x, y])
  let D (x : TorusSite N) :=
    ∑ y, Real.exp (r * torusDist x y) *
      |refAvgHessian b m N ν t F x y - zCirc b m N ν t F * refInvDerivT b m N ν t x y|
  have hD (x : TorusSite N) : 0 ≤ D x :=
    sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  obtain ⟨A, hA, hgenv⟩ := expNorm_le_envGrowth (N := N) r hr 3
  let E := B₃ * ((2 * p₃).factorial : ℝ) * Real.exp 1
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨(∑ x, D x) + E * A, hν, ht, hC, hT, hF, hi, ?_, ?_⟩
  · intro x
    exact (single_le_sum (fun y _ => hD y) (mem_univ x)).trans
      (le_add_of_nonneg_right (mul_nonneg hE hA.le))
  · intro φ xs
    refine (hg₃ φ xs).trans ?_
    have hp := mul_le_mul_of_nonneg_left (poly_to_exp ‖φ‖ (norm_nonneg _) p₃) hB₃
    have hb := mul_le_mul_of_nonneg_left (hgenv φ xs) hE
    have he : 0 ≤ envGrowth r 1 xs φ :=
      sum_nonneg fun x _ => by
        rw [Pi.one_apply, one_mul]
        exact mul_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _)
    change _ ≤ ((∑ x, D x) + E * A) * envGrowth r 1 xs φ
    calc
      _ ≤ E * Real.exp ‖φ‖ := hp.trans_eq (by unfold E; ring)
      _ ≤ (E * A) * envGrowth r 1 xs φ := hb.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sum_nonneg fun x _ => hD x)) he

end Phi44.Proofs
