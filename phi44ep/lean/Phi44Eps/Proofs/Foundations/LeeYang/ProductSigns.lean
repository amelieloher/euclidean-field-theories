module

public import Phi44Eps.Statements.Foundations.FndA.LeeYang
import Phi44Eps.Proofs.Foundations.LeeYang.ProductLimit
import Phi44Eps.Proofs.Foundations.LeeYang.SineFactor
import Phi44Eps.Proofs.Foundations.LeeYang.Zeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The product formula for signs

Target `newmanProductSigns : Phi44Eps.NewmanProductSigns.Stmt` (background F7; paper `paper/phi44eps.tex`, Lemma 5.3, line 833), without Hadamard's factorisation.

* `coshPolynomial J n`: for integers `n(x)` the polynomial `∑_s p(s) T_{⟨n,s⟩}` with the Chebyshev polynomials `T`; its value at `cosh(δz)` is `E[e^{z⟨δn,φ⟩}]`.
* `coshPolynomial_root`: by `leeYangZeros` its zeros are `cos θ` with `0 < θ ≤ π`.
* `isNewmanFunction_of_nat`: so `E[e^{z⟨δn,φ⟩}]` is the product of the factors `(cosh(δz) - cos θ)/(1 - cos θ)` of `isNewmanFunction_cosh_factor`.
* `newmanProductSigns`: a function `f ≥ 0` is the limit of `⌊(m+1)f⌋/(m+1)`, and `newmanProductLimit` applies.
-/

public section

open MeasureTheory Filter Finset Polynomial
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LeeYang

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `∑_s p(s) T_{⟨n,s⟩}`, a polynomial in `cosh(δz)`. -/
private noncomputable def coshPolynomial (J : Matrix X X ℝ) (n : X → ℕ) : ℂ[X] :=
  ∑ s : X → ℤˣ, C (signProb J s : ℂ) * Chebyshev.T ℂ (∑ x, (n x : ℤ) * (s x : ℤ))

private theorem eval_cosh (J : Matrix X X ℝ) (n : X → ℕ) (y : ℂ) :
    (coshPolynomial J n).eval (Complex.cosh y) = ∑ s : X → ℤˣ, (signProb J s : ℂ) * Complex.cosh ((∑ x, (n x : ℤ) * (s x : ℤ) : ℤ) * y) := by
  rw [coshPolynomial, eval_finsetSum]
  simp only [eval_mul, eval_C, Chebyshev.T_complex_cosh]

private theorem eval_one (J : Matrix X X ℝ) (n : X → ℕ) : (coshPolynomial J n).eval 1 = 1 := by
  have h := eval_cosh J n 0
  simp only [Complex.cosh_zero, mul_zero, mul_one] at h
  rw [h, ← Complex.ofReal_sum, sum_signProb, Complex.ofReal_one]

private theorem laplaceSum_eq_eval (J : Matrix X X ℝ) (n : X → ℕ) (δ : ℝ) (z : ℂ) :
    laplaceSum J (fun x => δ * n x) z = (coshPolynomial J n).eval (Complex.cosh (δ * z)) := by
  have h : laplaceSum J (fun x => δ * n x) z = (laplaceSum J (fun x => δ * n x) z + laplaceSum J (fun x => δ * n x) (-z)) / 2 := by
    rw [laplaceSum_neg]
    ring
  rw [h, eval_cosh, laplaceSum, laplaceSum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun s _ => ?_
  have e : ((∑ x, δ * n x * ((s x : ℤ) : ℝ) : ℝ) : ℂ) = δ * ((∑ x, (n x : ℤ) * (s x : ℤ) : ℤ) : ℂ) := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [e, Complex.cosh, show z * (δ * ((∑ x, (n x : ℤ) * (s x : ℤ) : ℤ) : ℂ)) = ((∑ x, (n x : ℤ) * (s x : ℤ) : ℤ) : ℂ) * (δ * z) by ring,
    show -z * (δ * ((∑ x, (n x : ℤ) * (s x : ℤ) : ℤ) : ℂ)) = -(((∑ x, (n x : ℤ) * (s x : ℤ) : ℤ) : ℂ) * (δ * z)) by ring]
  ring

/-- **The zeros are `cos θ` with `0 < θ ≤ π`**, by the theorem of Lee and Yang. -/
private theorem coshPolynomial_root {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (n : X → ℕ) {a : ℂ} (ha : (coshPolynomial J n).eval a = 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧ a = (Real.cos θ : ℝ) := by
  obtain ⟨y, rfl⟩ := Complex.cos_surjective a
  have h1 : y.im = 0 := by
    by_contra him
    refine leeYangZeros X J (fun x => (1 : ℝ) * n x) hJ (fun x => by positivity) (y * Complex.I) (by simpa using him) ?_
    rw [integral_exp_ferroLaw_one]
    change laplaceSum J _ _ = 0
    rw [laplaceSum_eq_eval, Complex.ofReal_one, one_mul, Complex.cosh_mul_I, ha]
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, y = t := ⟨y.re, Complex.ext rfl (by simpa using h1)⟩
  rw [← Complex.ofReal_cos] at ha ⊢
  refine ⟨Real.arccos (Real.cos t), Real.arccos_pos.2 (lt_of_le_of_ne (Real.cos_le_one t) fun h => ?_), Real.arccos_le_pi _, ?_⟩
  · rw [h, Complex.ofReal_one, eval_one] at ha
    exact one_ne_zero ha
  · rw [Real.cos_arccos (Real.neg_one_le_cos t) (Real.cos_le_one t)]

private theorem isNewmanFunction_roots (δ : ℝ) (R : Multiset ℂ) (hR : ∀ a ∈ R, ∃ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧ a = (Real.cos θ : ℝ)) :
    ∃ B : ℝ, IsNewmanFunction B fun z => (R.map fun a => (Complex.cosh (δ * z) - a) / (1 - a)).prod := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using IsNewmanFunction.one⟩
  | cons a R ih =>
    obtain ⟨B, hB⟩ := ih fun b hb => hR b (Multiset.mem_cons_of_mem hb)
    obtain ⟨θ, h0, h1, rfl⟩ := hR a (Multiset.mem_cons_self a R)
    obtain ⟨A, hA⟩ := isNewmanFunction_cosh_factor δ h0 h1
    exact ⟨A + B, by simpa only [Multiset.map_cons, Multiset.prod_cons] using hA.mul hB⟩

/-- **The product formula for `f = δn` with integers `n(x) ≥ 0`.** -/
private theorem isNewmanFunction_of_nat {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (n : X → ℕ) (δ : ℝ) :
    ∃ B : ℝ, IsNewmanFunction B (laplaceSum J fun x => δ * n x) := by
  set P := coshPolynomial J n with hP
  have hP0 : P ≠ 0 := fun h => by
    have := eval_one J n
    rw [← hP, h, eval_zero] at this
    exact zero_ne_one this
  obtain ⟨B, hB⟩ := isNewmanFunction_roots δ P.roots fun a ha => coshPolynomial_root hJ n ((mem_roots hP0).1 ha)
  have hev : ∀ w, P.eval w = P.leadingCoeff * (P.roots.map fun a => w - a).prod := fun w => by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  have h1 : P.leadingCoeff * (P.roots.map fun a => 1 - a).prod = 1 := by rw [← hev, hP, eval_one]
  refine ⟨B, ?_⟩
  convert hB using 1
  funext z
  have h2 : (P.roots.map fun a => 1 - a).prod ≠ 0 := right_ne_zero_of_mul_eq_one h1
  rw [laplaceSum_eq_eval, ← hP, hev, Multiset.prod_map_div, eq_div_iff h2]
  linear_combination (P.roots.map fun a => Complex.cosh (δ * z) - a).prod * h1

/-! ### From the transform to the law -/

omit [DecidableEq X] in
private theorem continuous_sum_mul (f : X → ℝ) : Continuous fun φ : X → ℝ => ∑ x, f x * φ x := by fun_prop

private theorem integral_map_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopologyEither ℝ E]
    (J : Matrix X X ℝ) (f : X → ℝ) {F : ℝ → E} (hF : Continuous F) :
    ∫ s, F s ∂((ferroLaw ⊤ 1 J 0).map fun φ => ∑ x, f x * φ x) = ∑ s : X → ℤˣ, signProb J s • F (∑ x, f x * ((s x : ℤ) : ℝ)) := by
  rw [integral_map (continuous_sum_mul f).aemeasurable hF.aestronglyMeasurable, integral_ferroLaw_one]

omit [DecidableEq X] in
private theorem isProbabilityMeasure_map (J : Matrix X X ℝ) (f : X → ℝ) : IsProbabilityMeasure ((ferroLaw ⊤ 1 J 0).map fun φ => ∑ x, f x * φ x) := by
  have := Signs.isProbabilityMeasure_ferroLaw_top 1 J 0
  exact (Measure.isProbabilityMeasure_map_iff (continuous_sum_mul f).aemeasurable).2 this

private theorem isNewmanProduct_of_isNewmanFunction {J : Matrix X X ℝ} {f : X → ℝ} {B : ℝ} (h : IsNewmanFunction B (laplaceSum J f)) :
    ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ((ferroLaw ⊤ 1 J 0).map fun φ => ∑ x, f x * φ x) v u := by
  obtain ⟨v, u, hv, hu0, hus, -, hF⟩ := h
  refine ⟨v, u, isProbabilityMeasure_map J f, fun c => ?_, hv, hu0, hus, fun z => ⟨multipliable_one_add_mul_sq hus z, ?_⟩⟩
  · have hc : Continuous fun s : ℝ => Real.exp (c * |s|) := by fun_prop
    exact (integrable_map_measure hc.aestronglyMeasurable (continuous_sum_mul f).aemeasurable).2 (Signs.integrable_ferroLaw_top 1 J 0 _)
  · have e : laplaceSum J f z = newmanTransform v u z := hF z
    rw [integral_map_sum J f (F := fun s : ℝ => Complex.exp (z * s)) (by fun_prop), ← newmanTransform, ← e, laplaceSum]
    simp only [Complex.real_smul]

omit [DecidableEq X] in
private theorem abs_sum_sign_le {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (s : X → ℤˣ) :
    |∑ x, f x * ((s x : ℤ) : ℝ)| ≤ ∑ x, g x := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have h1 : |((s x : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or (s x) with h | h <;> simp [h]
  rw [abs_mul, h1, mul_one, abs_of_nonneg (hf x)]
  exact hfg x

end LeeYang

open _root_.Phi44Eps.Proofs.LeeYang in
/-- **The product formula for signs** (background F7; Lemma 5.3, line 833, for `g = ∞`). -/
theorem newmanProductSigns : Phi44Eps.NewmanProductSigns.Stmt := by
  classical
  intro X _ J f hJ hf
  let δ : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  let n : ℕ → X → ℕ := fun m x => ⌊f x * ((m : ℝ) + 1)⌋₊
  let f' : ℕ → X → ℝ := fun m x => δ m * n m x
  have hf0 : ∀ m x, 0 ≤ f' m x := fun m x => by positivity
  have hle : ∀ m x, f' m x ≤ f x := fun m x => by
    have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have := Nat.floor_le (mul_nonneg (hf x) h0.le)
    change ((m : ℝ) + 1)⁻¹ * _ ≤ _
    rwa [inv_mul_le_iff₀ h0, mul_comm ((m : ℝ) + 1)]
  have hlim : ∀ x, Tendsto (fun m => f' m x) atTop (𝓝 (f x)) := fun x => by
    have h := (tendsto_nat_floor_mul_div_atTop (hf x)).comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, f', δ, n]
    rw [div_eq_inv_mul]
  have hN : ∀ m, ∃ (v : ℝ) (u : ℕ → ℝ), IsNewmanProduct ((ferroLaw ⊤ 1 J 0).map fun φ => ∑ x, f' m x * φ x) v u := fun m => by
    obtain ⟨B, hB⟩ := isNewmanFunction_of_nat hJ (n m) (δ m)
    exact isNewmanProduct_of_isNewmanFunction hB
  choose v u hvu using hN
  refine newmanProductLimit _ v u _ ((∑ x, f x) ^ 2) hvu (fun m => ?_) (isProbabilityMeasure_map J f) fun F => ?_
  · rw [integral_map_sum J (f' m) (F := fun s : ℝ => s ^ 2) (by fun_prop)]
    calc ∑ s : X → ℤˣ, signProb J s • (∑ x, f' m x * ((s x : ℤ) : ℝ)) ^ 2 ≤ ∑ s : X → ℤˣ, signProb J s * (∑ x, f x) ^ 2 := by
          refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (signProb_pos J s).le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_sign_le (hf0 m) (hle m) s) 2
      _ = _ := by rw [← sum_mul, sum_signProb, one_mul]
  · rw [integral_map_sum J f F.continuous]
    simp only [integral_map_sum J _ F.continuous]
    exact tendsto_finsetSum _ fun s _ => ((F.continuous.tendsto _).comp (tendsto_finsetSum _ fun x _ => (hlim x).mul_const _)).const_smul _

end Phi44Eps.Proofs
