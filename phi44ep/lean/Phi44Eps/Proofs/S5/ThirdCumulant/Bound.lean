module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FieldCovariance.Exponential
import Phi44Eps.Proofs.S5.ThirdCumulant.Formula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Third cumulants in an arbitrary field

Paper `paper/phi44eps.tex`, lines 932–956, Lemma 5.6. Let `q ≥ 0` and `X = ⟨q, φ - m(h)⟩`. The functions `e^X - e^{-X} ± X²` are nondecreasing in every spin. So the inequality
FKG bounds `|cov_h(X², ⟨f₃,φ⟩)|` by `cov_h(e^X - e^{-X}, ⟨f₃,φ⟩)`. The factor `e^{±X}` shifts the field by `±q`, which changes the mean by at most `G(0)q`. The general cumulant
follows by polarisation.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

/-- `e^u - e^{-u} + σu²` is nondecreasing for `|σ| ≤ 1`, since `cosh u > |u|` (line 943). -/
private theorem monotone_exp_sub_exp_add_sq {σ : ℝ} (hσ : |σ| ≤ 1) : Monotone fun u : ℝ => Real.exp u - Real.exp (-u) + σ * u ^ 2 := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp u - Real.exp (-u) + σ * u ^ 2) (Real.exp u + Real.exp (-u) + σ * (2 * u)) u := by
    refine (((Real.hasDerivAt_exp u).sub (hasDerivAt_neg u).exp).add ((hasDerivAt_pow 2 u).const_mul σ)).congr_deriv ?_
    norm_num
  refine monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => ?_
  rw [(hd u).deriv]
  have h1 : |σ * (2 * u)| ≤ 2 * |u| := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_of_le_one_left (by positivity) hσ
  have h2 := Real.quadratic_le_exp_of_nonneg (abs_nonneg u)
  have h3 : Real.exp |u| ≤ Real.exp u + Real.exp (-u) := by
    rcases abs_choice u with h | h <;> rw [h] <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]
  nlinarith [neg_abs_le (σ * (2 * u)), sq_nonneg (|u| - 1)]

variable {X : Type} [Fintype X]

private theorem continuous_linearSum (k : X → ℝ) : Continuous (linearSum univ k) := by
  unfold linearSum
  fun_prop

private theorem abs_linearSum_le (k φ : X → ℝ) : |linearSum univ k φ| ≤ (∑ x, |k x|) * ∑ x, |φ x| := by
  rw [linearSum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (mem_univ x)) (abs_nonneg _)

private theorem expBounded_exp_linearSum (k : X → ℝ) : ExpBounded fun φ : X → ℝ => Real.exp (linearSum univ k φ) := by
  refine ⟨(∑ x, |k x|) + 1, fun φ => ?_⟩
  have h0 : 0 ≤ ∑ x, |k x| := sum_nonneg fun x _ => abs_nonneg _
  have h1 : 0 ≤ ∑ x, |φ x| := sum_nonneg fun x _ => abs_nonneg _
  rw [Real.abs_exp]
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  linarith [le_abs_self (linearSum univ k φ), abs_linearSum_le k φ]

private theorem expBounded_linearSum (k : X → ℝ) : ExpBounded (linearSum univ k : (X → ℝ) → ℝ) := by
  refine ⟨(∑ x, |k x|) + 1, fun φ => ?_⟩
  have h0 : 0 ≤ ∑ x, |k x| := sum_nonneg fun x _ => abs_nonneg _
  have h1 : 0 ≤ ∑ x, |φ x| := sum_nonneg fun x _ => abs_nonneg _
  have h2 := Real.add_one_le_exp (((∑ x, |k x|) + 1) * ∑ x, |φ x|)
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  linarith [abs_linearSum_le k φ]

private theorem integral_linearSum {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h k : X → ℝ) :
    ∫ φ, linearSum univ k φ ∂ferroLaw g b J h = ∑ x, k x * fieldMean (ferroLaw g b J h) x := by
  unfold linearSum
  rw [integral_finsetSum _ fun x _ => (integrable_ferroLaw hg b J h (continuous_apply x) (FieldCovariance.expBounded_apply x)).const_mul (k x)]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

/-- The factor `e^{⟨k,φ⟩}` shifts the field by `k` (line 947). -/
private theorem integral_mul_exp_linearSum {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h k : X → ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, Real.exp (linearSum univ k φ) * F φ ∂ferroLaw g b J h =
      (∫ φ, Real.exp (linearSum univ k φ) ∂ferroLaw g b J h) * ∫ φ, F φ ∂ferroLaw g b J (h + k) := by
  have e (φ : X → ℝ) : Real.exp (ferroExponent J (h + k) φ) = Real.exp (linearSum univ k φ) * Real.exp (ferroExponent J h φ) := by
    rw [← Real.exp_add]
    congr 1
    simp only [ferroExponent, linearSum, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  have h1 := integral_exp_ferroExponent_pos hg b J (h + k)
  rw [integral_ferroLaw hg, integral_ferroLaw hg, integral_ferroLaw hg]
  simp only [e] at h1 ⊢
  rw [div_mul_div_comm, mul_comm (∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X), mul_div_mul_left _ _ h1.ne']
  congr 1
  exact integral_congr_ae (ae_of_all _ fun φ => by ring)

/-- `|m(h+k) - m(h)| ≤ G(0)|k|` (line 950). -/
private theorem abs_fieldMean_sub_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h k : X → ℝ) (x : X) :
    |fieldMean (ferroLaw g b J (h + k)) x - fieldMean (ferroLaw g b J h) x| ≤ ∑ y, pairMoment (ferroLaw g b J 0) x y * |k y| := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => fieldMean (ferroLaw g b J (h + t • k)) x)
      (∑ y, fieldCov (ferroLaw g b J (h + t • k)) x y * k y) t := by
    have h2 := HasDerivAt.comp_sub_const (x := t) (a := t) (f := fun r : ℝ => fieldMean (ferroLaw g b J (h + t • k + r • k)) x)
      (f' := ∑ y, fieldCov (ferroLaw g b J (h + t • k)) x y * k y)
      (by rw [sub_self]; exact (fieldDerivatives X g b J (h + t • k) k hgb hJ.1).2.1 x)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [add_assoc, ← add_smul, add_sub_cancel]
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ∑ y, pairMoment (ferroLaw g b J 0) x y * |k y|)
    (fun t _ => (hd t).hasDerivWithinAt) fun t _ => by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      obtain ⟨h1, h2⟩ := (arbitraryFieldCovariance X g b J (h + t • k) hgb hJ).2.2 x y
      rw [abs_mul, abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  simpa only [one_smul, zero_smul, add_zero, Real.norm_eq_abs] using key

/-- `|cov_h(e^X, ⟨f₃,φ⟩)| ≤ exp(½⟨|k|,G(0)|k|⟩) ⟨f₃,G(0)|k|⟩` for `X = ⟨k, φ - m(h)⟩` (lines 947–950). -/
private theorem abs_covariance_exp_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h k : X → ℝ)
    {f₃ : X → ℝ} (h₃ : ∀ x, 0 ≤ f₃ x) :
    |cov[fun φ => Real.exp (linearSum univ k φ - ∫ ψ, linearSum univ k ψ ∂ferroLaw g b J h), linearSum univ f₃; ferroLaw g b J h]| ≤
      Real.exp (absQuadratic (ferroLaw g b J 0) univ k / 2) * ∑ x, ∑ y, f₃ x * pairMoment (ferroLaw g b J 0) x y * |k y| := by
  have hg := hgb.1
  set m := ∫ ψ, linearSum univ k ψ ∂ferroLaw g b J h with hm
  have e1 (φ : X → ℝ) : Real.exp (linearSum univ k φ - m) = Real.exp (-m) * Real.exp (linearSum univ k φ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : ∫ φ, Real.exp (linearSum univ k φ - m) ∂ferroLaw g b J h ≤ Real.exp (absQuadratic (ferroLaw g b J 0) univ k / 2) := by
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun φ => ?_)) ((arbitraryFieldExponential X g b J h hgb hJ).2.2 univ k)
    rw [hm, integral_linearSum hg]
    simp only [linearSum, mul_sub, sum_sub_distrib]
  have hcov : cov[fun φ => Real.exp (linearSum univ k φ - m), linearSum univ f₃; ferroLaw g b J h] =
      (∫ φ, Real.exp (linearSum univ k φ - m) ∂ferroLaw g b J h) *
        ∑ x, f₃ x * (fieldMean (ferroLaw g b J (h + k)) x - fieldMean (ferroLaw g b J h) x) := by
    simp only [e1]
    rw [covariance_const_mul_left, covariance_ferroLaw hg b J h (continuous_linearSum k).rexp (expBounded_exp_linearSum k)
      (continuous_linearSum f₃) (expBounded_linearSum f₃), integral_mul_exp_linearSum hg, integral_linearSum hg, integral_linearSum hg,
      integral_const_mul]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have hE0 : 0 ≤ ∫ φ, Real.exp (linearSum univ k φ - m) ∂ferroLaw g b J h := integral_nonneg fun φ => (Real.exp_pos _).le
  rw [hcov, abs_mul, abs_of_nonneg hE0]
  refine mul_le_mul hE ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)) (abs_nonneg _) (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg (h₃ x)]
  refine (mul_le_mul_of_nonneg_left (abs_fieldMean_sub_le hgb hJ h k x) (h₃ x)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

private theorem linearSum_neg (k φ : X → ℝ) : linearSum univ (-k) φ = -linearSum univ k φ := by
  simp only [linearSum, Pi.neg_apply, neg_mul, sum_neg_distrib]

/-- The bound for `cum_h(⟨q,φ⟩,⟨q,φ⟩,⟨f₃,φ⟩)` (line 951). -/
private theorem abs_jointCumulant_square_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h : X → ℝ)
    {q f₃ : X → ℝ} (hq : ∀ x, 0 ≤ q x) (h₃ : ∀ x, 0 ≤ f₃ x) :
    |jointCumulant (ferroLaw g b J h) ![linearSum univ q, linearSum univ q, linearSum univ f₃]| ≤
      2 * (Real.exp ((∑ x, ∑ y, q x * pairMoment (ferroLaw g b J 0) x y * q y) / 2) *
        ∑ x, ∑ y, f₃ x * pairMoment (ferroLaw g b J 0) x y * q y) := by
  have hg := hgb.1
  have hP := isProbabilityMeasure_ferroLaw hg b J h
  have hqc := continuous_linearSum q
  have hqb := expBounded_linearSum q
  have h3c := continuous_linearSum f₃
  have h3b := expBounded_linearSum f₃
  set μ := ferroLaw g b J h with hμ
  set m := ∫ ψ, linearSum univ q ψ ∂μ with hm
  let Y : (X → ℝ) → ℝ := fun φ => linearSum univ q φ - m
  have hYc : Continuous Y := hqc.sub continuous_const
  have hL2 {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) : MemLp F 2 μ := by
    rw [memLp_two_iff_integrable_sq hF.aestronglyMeasurable]
    simp_rw [pow_two]
    exact integrable_ferroLaw hg b J h (hF.mul hF) (expBounded_mul hb hb)
  have hp : MemLp (fun φ => Real.exp (Y φ)) 2 μ := by
    have h1 := (hL2 hqc.rexp (expBounded_exp_linearSum q)).const_mul (Real.exp (-m))
    refine h1.ae_eq (ae_of_all _ fun φ => ?_)
    simp only [Y, ← Real.exp_add]
    congr 1
    ring
  have hn : MemLp (fun φ => Real.exp (-Y φ)) 2 μ := by
    have h1 := (hL2 (continuous_linearSum (-q)).rexp (expBounded_exp_linearSum (-q))).const_mul (Real.exp m)
    refine h1.ae_eq (ae_of_all _ fun φ => ?_)
    simp only [Y, ← Real.exp_add, linearSum_neg]
    congr 1
    ring
  have hs : MemLp (fun φ => Y φ ^ 2) 2 μ := by
    have h1 := ((hL2 (hqc.mul hqc) (expBounded_mul hqb hqb)).sub ((hL2 hqc hqb).const_mul (2 * m))).add (memLp_const (m ^ 2))
    refine h1.ae_eq (ae_of_all _ fun φ => ?_)
    simp only [Y, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have h3 : MemLp (linearSum univ f₃) 2 μ := hL2 h3c h3b
  have hmono {k : X → ℝ} (hk : ∀ x, 0 ≤ k x) : Monotone (linearSum univ k) := fun φ φ' hφ =>
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hφ x) (hk x)
  have hfkg {σ : ℝ} (hσ : |σ| ≤ 1) :
      0 ≤ cov[fun φ => Real.exp (Y φ), linearSum univ f₃; μ] - cov[fun φ => Real.exp (-Y φ), linearSum univ f₃; μ] +
        σ * cov[fun φ => Y φ ^ 2, linearSum univ f₃; μ] := by
    have key := (arbitraryFieldMonotone X g b J h hgb hJ).2 univ (fun φ => Real.exp (Y φ) - Real.exp (-Y φ) + σ * Y φ ^ 2) (linearSum univ f₃)
      (dependsOnSpins_univ _) (dependsOnSpins_univ _) ((hYc.rexp.sub hYc.neg.rexp).add (continuous_const.mul (hYc.pow 2))) h3c
      (fun φ φ' hφ => monotone_exp_sub_exp_add_sq hσ (sub_le_sub_right (hmono hq hφ) m)) (hmono h₃) ((hp.sub hn).add (hs.const_mul σ)) h3
    have e1 : (fun φ => Real.exp (Y φ) - Real.exp (-Y φ) + σ * Y φ ^ 2) =
        ((fun φ => Real.exp (Y φ)) - fun φ => Real.exp (-Y φ)) + fun φ => σ * Y φ ^ 2 := rfl
    rwa [e1, covariance_add_left (hp.sub hn) (hs.const_mul σ) h3, covariance_sub_left hp hn h3, covariance_const_mul_left] at key
  have hcum : jointCumulant μ ![linearSum univ q, linearSum univ q, linearSum univ f₃] = cov[fun φ => Y φ ^ 2, linearSum univ f₃; μ] := by
    have hi {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) : Integrable F μ := integrable_ferroLaw hg b J h hF hb
    rw [ThirdCumulant.jointCumulant_square μ (hi hqc hqb) (hi h3c h3b) (hi (hqc.mul hqc) (expBounded_mul hqb hqb))
      (hi (hqc.mul h3c) (expBounded_mul hqb h3b)) (hi ((hqc.mul hqc).mul h3c) (expBounded_mul (expBounded_mul hqb hqb) h3b)),
      covariance_eq_sub hs h3]
    rfl
  have hQ : absQuadratic (ferroLaw g b J 0) univ q = ∑ x, ∑ y, q x * pairMoment (ferroLaw g b J 0) x y * q y := by
    simp only [absQuadratic, abs_of_nonneg (hq _)]
  have hQ' : absQuadratic (ferroLaw g b J 0) univ (-q) = ∑ x, ∑ y, q x * pairMoment (ferroLaw g b J 0) x y * q y := by
    simp only [absQuadratic, Pi.neg_apply, abs_neg, abs_of_nonneg (hq _)]
  have b1 := abs_covariance_exp_le hgb hJ h q h₃
  have b2 := abs_covariance_exp_le hgb hJ h (-q) h₃
  have e2 (φ : X → ℝ) : linearSum univ (-q) φ - ∫ ψ, linearSum univ (-q) ψ ∂ferroLaw g b J h = -Y φ := by
    simp only [linearSum_neg, integral_neg, Y, hm, hμ]
    ring
  simp only [e2, hQ', Pi.neg_apply, abs_neg, abs_of_nonneg (hq _)] at b2
  simp only [hQ, abs_of_nonneg (hq _)] at b1
  have f1 := hfkg (σ := 1) (by simp)
  have f2 := hfkg (σ := -1) (by simp)
  have b1' := (abs_le.mp b1).2
  have b2' := (abs_le.mp b2).1
  rw [hcum, abs_le]
  constructor <;> linarith only [f1, f2, b1', b2']

/-- Lemma 5.6 for functions on all sites. -/
private theorem abs_jointCumulant_le {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (h : X → ℝ)
    {f₁ f₂ f₃ : X → ℝ} (h₁ : ∀ x, 0 ≤ f₁ x) (h₂ : ∀ x, 0 ≤ f₂ x) (h₃ : ∀ x, 0 ≤ f₃ x) :
    |jointCumulant (ferroLaw g b J h) ![linearSum univ f₁, linearSum univ f₂, linearSum univ f₃]| ≤
      2 * Real.exp ((∑ x, ∑ y, (f₁ x + f₂ x) * pairMoment (ferroLaw g b J 0) x y * (f₁ y + f₂ y)) / 2) *
        ∑ x, ∑ y, f₃ x * pairMoment (ferroLaw g b J 0) x y * (f₁ y + f₂ y) := by
  have hg := hgb.1
  have hi {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) : Integrable F (ferroLaw g b J h) := integrable_ferroLaw hg b J h hF hb
  have c (k : X → ℝ) := continuous_linearSum k
  have e (k : X → ℝ) := expBounded_linearSum k
  have hpol := ThirdCumulant.two_mul_jointCumulant (ferroLaw g b J h) (hi (c f₁) (e f₁)) (hi (c f₂) (e f₂))
    (hi ((c f₁).mul (c f₁)) (expBounded_mul (e f₁) (e f₁))) (hi ((c f₁).mul (c f₂)) (expBounded_mul (e f₁) (e f₂)))
    (hi ((c f₂).mul (c f₂)) (expBounded_mul (e f₂) (e f₂))) (hi ((c f₁).mul (c f₃)) (expBounded_mul (e f₁) (e f₃)))
    (hi ((c f₂).mul (c f₃)) (expBounded_mul (e f₂) (e f₃)))
    (hi (((c f₁).mul (c f₁)).mul (c f₃)) (expBounded_mul (expBounded_mul (e f₁) (e f₁)) (e f₃)))
    (hi (((c f₁).mul (c f₂)).mul (c f₃)) (expBounded_mul (expBounded_mul (e f₁) (e f₂)) (e f₃)))
    (hi (((c f₂).mul (c f₂)).mul (c f₃)) (expBounded_mul (expBounded_mul (e f₂) (e f₂)) (e f₃)))
  have hadd : (fun φ => linearSum univ f₁ φ + linearSum univ f₂ φ) = linearSum univ fun x => f₁ x + f₂ x := by
    funext φ
    simp only [linearSum, add_mul, sum_add_distrib]
  rw [hadd] at hpol
  have hG (x y : X) : 0 ≤ pairMoment (ferroLaw g b J 0) x y := by
    obtain ⟨h1, h2⟩ := (arbitraryFieldCovariance X g b J h hgb hJ).2.2 x y
    exact h1.trans h2
  have bf := abs_jointCumulant_square_le hgb hJ h (q := fun x => f₁ x + f₂ x) (fun x => add_nonneg (h₁ x) (h₂ x)) h₃
  have b₁ := abs_jointCumulant_square_le hgb hJ h h₁ h₃
  have b₂ := abs_jointCumulant_square_le hgb hJ h h₂ h₃
  have hB : ∑ x, ∑ y, f₃ x * pairMoment (ferroLaw g b J 0) x y * (f₁ y + f₂ y) =
      (∑ x, ∑ y, f₃ x * pairMoment (ferroLaw g b J 0) x y * f₁ y) + ∑ x, ∑ y, f₃ x * pairMoment (ferroLaw g b J 0) x y * f₂ y := by
    simp only [mul_add, sum_add_distrib]
  have hB0 {k : X → ℝ} (hk : ∀ x, 0 ≤ k x) : 0 ≤ ∑ x, ∑ y, f₃ x * pairMoment (ferroLaw g b J 0) x y * k y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (h₃ x) (hG x y)) (hk y)
  have hexp {k : X → ℝ} (hk : ∀ x, 0 ≤ k x) (hle : ∀ x, k x ≤ f₁ x + f₂ x) :
      Real.exp ((∑ x, ∑ y, k x * pairMoment (ferroLaw g b J 0) x y * k y) / 2) ≤
        Real.exp ((∑ x, ∑ y, (f₁ x + f₂ x) * pairMoment (ferroLaw g b J 0) x y * (f₁ y + f₂ y)) / 2) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) zero_le_two)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hle x) (hG x y)) (hle y) (hk y) (mul_nonneg ((hk x).trans (hle x)) (hG x y))
  have c₁ := mul_le_mul_of_nonneg_right (hexp h₁ fun x => le_add_of_nonneg_right (h₂ x)) (hB0 h₁)
  have c₂ := mul_le_mul_of_nonneg_right (hexp h₂ fun x => le_add_of_nonneg_left (h₁ x)) (hB0 h₂)
  rw [hB] at bf ⊢
  rw [mul_add] at bf
  rw [mul_assoc, mul_add]
  obtain ⟨l1, u1⟩ := abs_le.mp bf
  obtain ⟨l2, u2⟩ := abs_le.mp b₁
  obtain ⟨l3, u3⟩ := abs_le.mp b₂
  rw [abs_le]
  constructor <;> linarith only [hpol, l1, u1, l2, u2, l3, u3, c₁, c₂]

/-- **Lemma 5.6** (e.ferro.third): third cumulants of a finite ferromagnet in an arbitrary field. -/
theorem thirdCumulantInField : Phi44Eps.ThirdCumulantInField.Stmt := by
  classical
  intro X _ g b J h hgb hJ
  obtain ⟨h1, h2, _⟩ := arbitraryFieldCovariance X g b J h hgb hJ
  refine ⟨h1, h2, fun s f₁ f₂ f₃ h₁ h₂ h₃ => ?_⟩
  have h0 {k : X → ℝ} (hk : ∀ x, 0 ≤ k x) (x : X) : 0 ≤ if x ∈ s then k x else 0 := by
    split_ifs
    exacts [hk x, le_rfl]
  have key := abs_jointCumulant_le hgb hJ h (h0 h₁) (h0 h₂) (h0 h₃)
  have hs (F : X → ℝ) : ∑ x, (if x ∈ s then F x else 0) = ∑ x ∈ s, F x := by rw [sum_ite_mem, univ_inter]
  have hl (k : X → ℝ) : linearSum univ (fun x => if x ∈ s then k x else 0) = linearSum s k := by
    funext φ
    simp only [linearSum, ite_mul, zero_mul, hs]
  have hadd (x : X) : ((if x ∈ s then f₁ x else 0) + if x ∈ s then f₂ x else 0) = if x ∈ s then f₁ x + f₂ x else 0 := by
    split_ifs <;> simp
  simpa only [hl, hadd, ite_mul, zero_mul, mul_ite, mul_zero, hs, sum_ite_irrel, sum_const_zero] using key

end Phi44Eps.Proofs
