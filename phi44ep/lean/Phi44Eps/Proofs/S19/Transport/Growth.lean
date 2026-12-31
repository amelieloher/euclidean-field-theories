module

public import Phi44Eps.Statements.S5.FieldStatements
public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FieldCovariance.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The mean of a function of polynomial growth, as a function of the source

Paper `paper/phi44eps.tex`, line 8129: `f(k) = E_{r,k}[F]`. The proof of Lemma 19.3 uses `f` in the formula of Helffer and Sjöstrand, so `f` and its gradient have to grow at most polynomially. The mean `m(k)`
grows at most linearly, since its derivative `G(k)` is bounded by `G(0)`, and `φ - m(k)` has exponential moments that are bounded uniformly in `k` (Lemma 5.5(iv)). So the mean of `(1 + ‖φ‖)^p` is at most
`C (1 + ‖k‖)^p`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Transport

open _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X]

/-- A coordinate grows at most linearly. -/
theorem growth_coord (y : X) : HasPolyGrowth fun φ : X → ℝ => φ y :=
  ⟨1, 1, fun φ => by
    rw [one_mul, pow_one]
    exact (norm_le_pi_norm φ y).trans (le_add_of_nonneg_left zero_le_one)⟩

variable [DecidableEq X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

/-- A coordinate is a function of class `C¹` of polynomial growth. -/
theorem isPolyC1_coord (y : X) : IsPolyC1 fun φ : X → ℝ => φ y := by
  refine isPolyC1_of_fderiv (contDiff_apply ℝ ℝ y) (growth_coord y) ?_
  have h (u : X → ℝ) : fderiv ℝ (fun φ : X → ℝ => φ y) u = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y).fderiv
  rw [funext h]
  exact HasPolyGrowth.const _

/-- The mean grows at most linearly in the source. -/
private theorem exists_mean_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k : X → ℝ, 1 + ‖fieldMean (ferroLaw g b J k)‖ ≤ L * (1 + ‖k‖) := by
  set K := ∑ x, ∑ y, pairMoment (ferroLaw g b J 0) x y with hK
  have hc (k : X → ℝ) := (arbitraryFieldCovariance X g b J k hgb hJ).2.2
  have h0 (x y : X) : 0 ≤ pairMoment (ferroLaw g b J 0) x y := (hc 0 x y).1.trans (hc 0 x y).2
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h0 x y
  have hle (x y : X) : pairMoment (ferroLaw g b J 0) x y ≤ K :=
    (Finset.single_le_sum (f := fun y => pairMoment (ferroLaw g b J 0) x y) (fun y _ => h0 x y) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, pairMoment (ferroLaw g b J 0) x y) (fun x _ => Finset.sum_nonneg fun y _ => h0 x y) (Finset.mem_univ x))
  set M := ‖fieldMean (ferroLaw g b J 0)‖ with hM
  have hm (k : X → ℝ) : ‖fieldMean (ferroLaw g b J k)‖ ≤ M + Fintype.card X * K * ‖k‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
    obtain ⟨h1, h2⟩ := meanSourceDerivative X g b J hgb hJ.1 (fun φ => φ y) (continuous_apply y) (growth_coord y)
    have hb (z : X → ℝ) : ‖fderiv ℝ (fun h => ∫ φ, φ y ∂ferroLaw g b J h) z‖ ≤ Fintype.card X * K := by
      refine (norm_fderiv_le _ z).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hK0).2 fun x => ?_) (Nat.cast_nonneg _))
      rw [(h2 z).2 x, Real.norm_eq_abs]
      exact (abs_of_nonneg (hc z x y).1).trans_le ((hc z x y).2.trans (hle x y))
    have h3 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => h1.differentiable one_ne_zero z) (fun z _ => hb z) (Set.mem_univ 0) (Set.mem_univ k)
    rw [sub_zero] at h3
    have h4 : ‖∫ φ, φ y ∂ferroLaw g b J 0‖ ≤ M := norm_le_pi_norm (fieldMean (ferroLaw g b J 0)) y
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add h4 h3)
  refine ⟨1 + M + Fintype.card X * K, by positivity, fun k => ?_⟩
  have h1 := hm k
  have h2 := norm_nonneg k
  have h3 : 0 ≤ Fintype.card X * K := by positivity
  have h4 : 0 ≤ M := norm_nonneg _
  nlinarith only [h1, h2, h3, mul_nonneg h4 h2]

omit [DecidableEq X] in
/-- `(1 + ‖δ‖)^p ≤ p! e (1 + ∑ₓ (e^{δ(x)} + e^{-δ(x)}))`. -/
private theorem pow_le_exp (p : ℕ) (δ : X → ℝ) : (1 + ‖δ‖) ^ p ≤ p.factorial * Real.exp 1 * (1 + ∑ x, (Real.exp (δ x) + Real.exp (-δ x))) := by
  have h1 := Real.pow_div_factorial_le_exp (1 + ‖δ‖) (by positivity) p
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hp, Real.exp_add] at h1
  have hs : 0 ≤ ∑ x, (Real.exp (δ x) + Real.exp (-δ x)) := Finset.sum_nonneg fun x _ => by positivity
  have h2 : Real.exp ‖δ‖ ≤ 1 + ∑ x, (Real.exp (δ x) + Real.exp (-δ x)) := by
    obtain hX | hX := isEmpty_or_nonempty X
    · simp [Subsingleton.elim δ 0]
    · obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖δ x‖
      have h3 : ‖δ‖ ≤ |δ x| := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hx
      have h4 : Real.exp |δ x| ≤ Real.exp (δ x) + Real.exp (-δ x) := Real.exp_abs_le (δ x)
      have h5 := Finset.single_le_sum (f := fun x => Real.exp (δ x) + Real.exp (-δ x)) (fun x _ => by positivity) (Finset.mem_univ x)
      linarith only [Real.exp_le_exp.2 h3, h4, h5]
  refine h1.trans ?_
  rw [mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The mean of a power of `1 + ‖φ‖` grows at most polynomially. -/
private theorem exists_moment_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (p : ℕ) :
    ∃ C : ℝ, ∀ k : X → ℝ, ∫ φ, (1 + ‖φ‖) ^ p ∂ferroLaw g b J k ≤ C * (1 + ‖k‖) ^ p := by
  obtain ⟨L, hL, hm⟩ := exists_mean_le hgb hJ
  set A := ∑ x, 2 * Real.exp (absQuadratic (ferroLaw g b J 0) {x} 1 / 2) with hA
  refine ⟨p.factorial * Real.exp 1 * (1 + A) * L ^ p, fun k => ?_⟩
  have hP := isProbabilityMeasure_ferroLaw hgb.1 b J k
  obtain ⟨-, -, hsub⟩ := arbitraryFieldExponential X g b J k hgb hJ
  set m := fieldMean (ferroLaw g b J k) with hmdef
  have hexp (s : ℝ) (x : X) : Integrable (fun φ : X → ℝ => Real.exp (s * (φ x - m x))) (ferroLaw g b J k) := by
    have h1 : ExpBounded fun φ : X → ℝ => Real.exp (s * (φ x - m x)) := by
      refine ⟨Real.exp (|s| * |m x|) + |s|, fun φ => ?_⟩
      have h2 : |φ x| ≤ ∑ y, |φ y| := Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
      have hS : 0 ≤ ∑ y, |φ y| := (abs_nonneg _).trans h2
      rw [Real.abs_exp]
      have h3 : s * (φ x - m x) ≤ |s| * |m x| + |s| * ∑ y, |φ y| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [h2])) (abs_nonneg _)
      refine (Real.exp_le_exp.2 h3).trans ?_
      rw [Real.exp_add]
      refine mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) hS
    exact integrable_ferroLaw hgb.1 b J k (by fun_prop) h1
  have hbd (s : ℝ) (hs : |s| = 1) (x : X) : ∫ φ, Real.exp (s * (φ x - m x)) ∂ferroLaw g b J k ≤ Real.exp (absQuadratic (ferroLaw g b J 0) {x} 1 / 2) := by
    have h1 := hsub {x} fun _ => s
    simp only [Finset.sum_singleton, absQuadratic, hs] at h1
    simpa only [absQuadratic, Finset.sum_singleton, Pi.one_apply, abs_one] using h1
  have hpos (x : X) : Integrable (fun φ : X → ℝ => Real.exp (φ x - m x)) (ferroLaw g b J k) := by simpa only [one_mul] using hexp 1 x
  have hneg (x : X) : Integrable (fun φ : X → ℝ => Real.exp (-(φ x - m x))) (ferroLaw g b J k) := by simpa only [neg_one_mul] using hexp (-1) x
  have hpair (x : X) : Integrable (fun φ : X → ℝ => Real.exp (φ x - m x) + Real.exp (-(φ x - m x))) (ferroLaw g b J k) := (hpos x).add (hneg x)
  have hsum : Integrable (fun φ : X → ℝ => 1 + ∑ x, (Real.exp (φ x - m x) + Real.exp (-(φ x - m x)))) (ferroLaw g b J k) :=
    (integrable_const _).add (integrable_finsetSum _ fun x _ => hpair x)
  have hpt (φ : X → ℝ) : (1 + ‖φ‖) ^ p ≤ (1 + ‖m‖) ^ p * (p.factorial * Real.exp 1 * (1 + ∑ x, (Real.exp (φ x - m x) + Real.exp (-(φ x - m x))))) := by
    have h1 : 1 + ‖φ‖ ≤ (1 + ‖m‖) * (1 + ‖φ - m‖) := by
      have h2 := norm_le_norm_add_norm_sub' φ m
      nlinarith only [h2, mul_nonneg (norm_nonneg m) (norm_nonneg (φ - m))]
    refine (pow_le_pow_left₀ (by positivity) h1 p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_exp p (φ - m)) (by positivity)
  have hmean : ∫ φ, (1 + ∑ x, (Real.exp (φ x - m x) + Real.exp (-(φ x - m x)))) ∂ferroLaw g b J k ≤ 1 + A := by
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun x _ => hpair x), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun x _ => hpair x]
    refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
    rw [integral_add (hpos x) (hneg x), two_mul]
    have h3 := hbd 1 abs_one x
    have h4 := hbd (-1) (by simp) x
    simp only [one_mul, neg_one_mul] at h3 h4
    exact add_le_add h3 h4
  refine (integral_mono_of_nonneg (ae_of_all _ fun φ => by positivity) ((hsum.const_mul _).const_mul _) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul, integral_const_mul]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => by positivity
  calc (1 + ‖m‖) ^ p * (p.factorial * Real.exp 1 * ∫ φ, (1 + ∑ x, (Real.exp (φ x - m x) + Real.exp (-(φ x - m x)))) ∂ferroLaw g b J k)
      ≤ (L * (1 + ‖k‖)) ^ p * (p.factorial * Real.exp 1 * (1 + A)) := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) (hm k) p) (mul_le_mul_of_nonneg_left hmean (by positivity)) ?_ (by positivity)
        refine mul_nonneg (by positivity) (integral_nonneg fun φ => ?_)
        exact add_nonneg zero_le_one (Finset.sum_nonneg fun x _ => by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The mean of a continuous function of polynomial growth grows at most polynomially in the source. -/
theorem growth_mean (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) :
    HasPolyGrowth fun k => ∫ φ, F φ ∂ferroLaw g b J k := by
  obtain ⟨C, p, hC, hp⟩ := exists_growth hF
  obtain ⟨D, hD⟩ := exists_moment_le hgb hJ p
  refine ⟨C * D, p, fun k => ?_⟩
  have hi : Integrable (fun φ : X → ℝ => (1 + ‖φ‖) ^ p) (ferroLaw g b J k) := by
    refine integrable_ferroLaw hgb.1 b J k (by fun_prop) (MeanSource.expBounded_of_hasPolyGrowth ⟨1, p, fun φ => ?_⟩)
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
  refine (norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ hp)).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD k) hC

/-- The mean `f(k) = E_k[F]` is of class `C¹`, and it grows, with its gradient `cov_k(φ, F)`, at most polynomially. -/
theorem isPolyC1_mean (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {F : (X → ℝ) → ℝ} (hFc : Continuous F) (hF : HasPolyGrowth F) :
    IsPolyC1 fun k => ∫ φ, F φ ∂ferroLaw g b J k := by
  obtain ⟨h1, h2⟩ := meanSourceDerivative X g b J hgb hJ.1 F hFc hF
  refine ⟨h1, growth_mean hgb hJ hF, ?_⟩
  -- the components of the gradient
  have hx (x : X) : HasPolyGrowth fun k => spinGradient (fun k => ∫ φ, F φ ∂ferroLaw g b J k) k x := by
    have h3 := growth_mean hgb hJ (growth_mul (growth_coord x) hF)
    have h4 := growth_mul (growth_mean hgb hJ (growth_coord x)) (growth_mean hgb hJ hF)
    refine growth_mono (growth_add h3 h4) 1 fun k => ?_
    rw [one_mul, (h2 k).2 x, covariance_ferroLaw hgb.1 b J k (continuous_apply x) (FieldCovariance.expBounded_apply x) hFc (MeanSource.expBounded_of_hasPolyGrowth hF),
      Real.norm_of_nonneg (add_nonneg (abs_nonneg (∫ φ, φ x * F φ ∂ferroLaw g b J k)) (abs_nonneg _))]
    exact abs_sub _ _
  choose C p hC hp using fun x => exists_growth (hx x)
  refine ⟨∑ x, C x, ∑ x, p x, fun k => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => hC x) (by positivity))).2 fun x => (hp x k).trans ?_
  refine mul_le_mul (Finset.single_le_sum (fun x _ => hC x) (Finset.mem_univ x)) (pow_le_pow_right₀ (one_le_rho k) ?_) (by positivity) (Finset.sum_nonneg fun x _ => hC x)
  exact Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

end Phi44Eps.Proofs.Transport
