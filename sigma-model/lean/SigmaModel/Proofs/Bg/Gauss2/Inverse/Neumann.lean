module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Weak
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# GaussianNeumannInverse

Finite angle-series alternative at L3302–L3314 and L3345–L3356.
The weighted test and telescoping follow `approx_inverse` in this repository's
earlier survey.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real

namespace SigmaModel.Bg
namespace GaussianInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem weighted_fderiv {W φ : (ι → ℝ) → ℝ} (hW : ContDiff ℝ 1 W)
    (hφ : ContDiff ℝ 1 φ) (x : ι → ℝ) :
    fderiv ℝ (fun y => φ y * exp (-W y)) x =
      exp (-W x) • fderiv ℝ φ x - (φ x * exp (-W x)) • fderiv ℝ W x := by
  have h := ((hφ.differentiable one_ne_zero x).hasFDerivAt.mul
    (hW.differentiable one_ne_zero x).hasFDerivAt.neg.exp).fderiv
  change fderiv ℝ (fun y => φ y * exp (-W y)) x = _ at h
  rw [h]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, _root_.neg_apply,
    Pi.neg_apply, smul_eq_mul]
  ring

private theorem bounded_weighted_test {W φ : (ι → ℝ) → ℝ} {D : ℝ} {B : ι → ℝ}
    (hW : ContDiff ℝ 1 W) (hD : ∀ x, |W x| ≤ D) (hB : ∀ x i, |coordDeriv i W x| ≤ B i)
    (hφ : IsGaussianWeakTest φ) : IsGaussianWeakTest (fun x => φ x * exp (-W x)) := by
  obtain ⟨hc, A, L, hb⟩ := hφ
  have hw (x : ι → ℝ) : exp (-W x) ≤ exp D :=
    exp_le_exp.2 ((neg_le_abs _).trans (hD x))
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb 0).1
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb 0).2
  have hn (x : ι → ℝ) : ‖fderiv ℝ W x‖ ≤ ∑ i, B i := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun i _ =>
      (abs_nonneg _).trans (hB x i)) fun v => ?_
    rw [fderiv_eq_coord_sum, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hB x i) (norm_le_pi_norm v i) (norm_nonneg _)
      ((abs_nonneg _).trans (hB x i))
  refine ⟨hc.mul hW.neg.exp, A * exp D, exp D * L + A * exp D * (∑ i, B i), fun x => ?_⟩
  constructor
  · rw [abs_mul, abs_exp]
    exact mul_le_mul (hb x).1 (hw x) (exp_nonneg _) hA
  · rw [weighted_fderiv hW hc]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_exp]
      exact mul_le_mul (hw x) (hb x).2 (norm_nonneg _) (exp_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_exp]
      exact mul_le_mul (mul_le_mul (hb x).1 (hw x) (exp_nonneg _) hA)
        (hn x) (norm_nonneg _) (by positivity)

omit [Fintype ι] [DecidableEq ι] in
private theorem exp_bound {W : (ι → ℝ) → ℝ} {D : ℝ} (hD : ∀ x, |W x| ≤ D)
    (x : ι → ℝ) : |exp (-W x)| ≤ exp D := by
  rw [abs_exp]
  exact exp_le_exp.2 ((neg_le_abs _).trans (hD x))

private theorem tilted_step {P : Matrix ι ι ℝ} (m : ι → ℝ) (hP : P.PosDef)
    {W g φ : (ι → ℝ) → ℝ} {D A : ℝ} {B : ι → ℝ}
    (hW : ContDiff ℝ 1 W) (hD : ∀ x, |W x| ≤ D) (hB : ∀ x i, |coordDeriv i W x| ≤ B i)
    (hg : Measurable g) (hA : ∀ x, |g x| ≤ A) (hφ : IsGaussianWeakTest φ)
    {S : ℝ} (hS : ∀ x, |-(∑ i, coordDeriv i W x * gaussianG0 P m g x i)| ≤ S) :
    let ν := gaussianCoords m P
    let μ := ν.tilted (fun x => -W x)
    let Tg := fun x => -(∑ i, coordDeriv i W x * gaussianG0 P m g x i)
    let c := ∫ x, g x ∂ν
    let l := fun x => ∑ i, coordDeriv i φ x * gaussianG0 P m g x i
    let r := fun x => (g x - c - Tg x) * φ x
    Integrable l μ ∧ Integrable r μ ∧ (∫ x, l x ∂μ) = ∫ x, r x ∂μ := by
  intro ν μ Tg c l r
  let e := fun x => exp (-W x)
  let ψ := fun x => φ x * e x
  obtain ⟨hc, M, L, htest⟩ := hφ
  obtain ⟨_, hG, _, hw⟩ := GaussianWeakInverse.proof P m g A hP
    ((abs_nonneg _).trans (hA 0)) hg hA
  obtain ⟨hil, hir, heq⟩ := hw ψ (bounded_weighted_test hW hD hB ⟨hc, M, L, htest⟩)
  have hem : Measurable e := hW.continuous.measurable.neg.exp
  have hei : Integrable e ν := integrable_of_bound hem (exp_bound hD)
  have hψm : Measurable ψ := hc.continuous.measurable.mul hem
  have htgm : Measurable Tg := Measurable.neg (Finset.measurable_sum _ fun i _ =>
    (continuous_coordDeriv hW i).measurable.mul ((measurable_pi_apply i).comp hG))
  have hTi : Integrable (fun x => Tg x * ψ x) ν := by
    refine integrable_of_bound (htgm.mul hψm) (A := S * (M * exp D)) fun x => ?_
    change |Tg x * (φ x * e x)| ≤ _
    rw [abs_mul, abs_mul]
    have hM := (abs_nonneg _).trans (htest 0).1
    exact mul_le_mul (hS x) (mul_le_mul (htest x).1 (exp_bound hD x) (abs_nonneg _) hM)
      (by positivity) ((abs_nonneg _).trans (hS x))
  have hl (x : ι → ℝ) :
      (∑ i, coordDeriv i ψ x * gaussianG0 P m g x i) = e x * l x + Tg x * ψ x := by
    have hd (i : ι) : coordDeriv i ψ x =
        e x * coordDeriv i φ x - ψ x * coordDeriv i W x := by
      simp only [coordDeriv, ψ, e, weighted_fderiv hW hc, _root_.sub_apply, _root_.smul_apply,
        smul_eq_mul]
    simp only [hd, l, Tg, neg_mul, ← sub_eq_add_neg]
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hr (x : ι → ℝ) : e x * r x = (g x - c) * ψ x - Tg x * ψ x := by
    dsimp [r, ψ]
    ring
  have hil' : Integrable (fun x => e x * l x) ν := by
    convert hil.sub hTi using 1
    funext x
    change e x * l x = (∑ i, coordDeriv i ψ x * gaussianG0 P m g x i) - Tg x * ψ x
    rw [hl]
    ring
  have hir' : Integrable (fun x => e x * r x) ν := by
    convert hir.sub hTi using 1
    funext x
    exact hr x
  have hrew (q : (ι → ℝ) → ℝ) : (∫ x, q x ∂μ) =
      (∫ x, e x * q x ∂ν) / ∫ x, e x ∂ν := by
    rw [MeasureTheory.integral_tilted]
    simp only [smul_eq_mul, ← integral_div, div_mul_eq_mul_div, e]
  have hcombine : (∫ x, e x * l x ∂ν) = ∫ x, e x * r x ∂ν := by
    change (∫ x, ∑ i, coordDeriv i ψ x * gaussianG0 P m g x i ∂ν) =
      ∫ x, (g x - c) * ψ x ∂ν at heq
    simp only [hl, integral_add hil' hTi] at heq
    have hir₀ : Integrable (fun x => (g x - c) * ψ x) ν := hir
    simp only [hr, integral_sub hir₀ hTi]
    linarith
  refine ⟨(integrable_tilted_iff hei l).2 hil', (integrable_tilted_iff hei r).2 hir', ?_⟩
  rw [hrew, hrew, hcombine]

private theorem iterate_bound {P : Matrix ι ι ℝ} (hP : P.PosDef) (m : ι → ℝ)
    {W f : (ι → ℝ) → ℝ} {A : ℝ} {B : ι → ℝ}
    (hW : ContDiff ℝ 1 W) (hB : ∀ x i, |coordDeriv i W x| ≤ B i)
    (hBn : ∀ i, 0 ≤ B i) (hAn : 0 ≤ A) (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) :
    let T := fun g x => -(∑ i, coordDeriv i W x * gaussianG0 P m g x i)
    let K := ∑ i, B i * (π / 2) * sqrt (P i i)
    ∀ h : ℕ, Measurable (T^[h] f) ∧ (∀ x, |T^[h] f x| ≤ A * K ^ h) := by
  intro T K h
  have hK : 0 ≤ K := sum_nonneg fun i _ => by have := hBn i; positivity
  induction h with
  | zero => simpa using And.intro hf hA
  | succ h ih =>
    obtain ⟨_, hm, hb, _⟩ := GaussianWeakInverse.proof P m (T^[h] f) (A * K ^ h) hP
      (by positivity) ih.1 ih.2
    rw [Function.iterate_succ_apply']
    refine ⟨Measurable.neg (Finset.measurable_sum _ fun i _ =>
      (continuous_coordDeriv hW i).measurable.mul ((measurable_pi_apply i).comp hm)), fun x => ?_⟩
    change |-(∑ i, coordDeriv i W x * gaussianG0 P m (T^[h] f) x i)| ≤ _
    rw [abs_neg, ← Real.norm_eq_abs]
    calc
      _ ≤ ∑ i, B i * (A * K ^ h * (π / 2) * sqrt (P i i)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hB x i) (hb x i) (abs_nonneg _) (hBn i)
      _ = ∑ i, (A * K ^ h) * (B i * (π / 2) * sqrt (P i i)) :=
        sum_congr rfl fun i _ => by ring
      _ = A * K ^ (h + 1) := by rw [← mul_sum, pow_succ, ← mul_assoc]

private theorem correction_bound {A K Q : ℝ} {g : ℕ → ℝ}
    (h : ∀ n, |g n| ≤ A * K ^ n * Q) (J : ℕ) :
    |(∑ n ∈ range (J + 1), g n) - g 0| ≤ A * Q * ∑ n ∈ range J, K ^ (n + 1) := by
  rw [sum_range_succ', add_sub_cancel_right, mul_sum, ← Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => (h (n + 1)).trans_eq (by ring))

private theorem finite_pairing {P : Matrix ι ι ℝ} (hP : P.PosDef) (m : ι → ℝ)
    {W f φ : (ι → ℝ) → ℝ} {D : ℝ} {B : ι → ℝ} (J : ℕ)
    (hW : ContDiff ℝ 1 W) (hD : ∀ x, |W x| ≤ D) (hB : ∀ x i, |coordDeriv i W x| ≤ B i)
    (hφ : IsGaussianWeakTest φ) :
    let ν := gaussianCoords m P
    let μ := ν.tilted (fun x => -W x)
    let T := fun g x => -(∑ i, coordDeriv i W x * gaussianG0 P m g x i)
    let u := fun x i => ∑ h ∈ range (J + 1), gaussianG0 P m (T^[h] f) x i
    let ε := T^[J + 1] f
    let c := ∑ h ∈ range (J + 1), ∫ x, T^[h] f x ∂ν
    ∀ (M : ℕ → ℝ), (∀ h, Measurable (T^[h] f) ∧ ∀ x, |T^[h] f x| ≤ M h) →
    let l := fun x => ∑ i, coordDeriv i φ x * u x i
    let r := fun x => (f x - c - ε x) * φ x
    Integrable l μ ∧ Integrable r μ ∧ (∫ x, l x ∂μ) = ∫ x, r x ∂μ := by
  intro ν μ T u ε c M hM l r
  let lh (h : ℕ) (x : ι → ℝ) := ∑ i, coordDeriv i φ x * gaussianG0 P m (T^[h] f) x i
  let rh (h : ℕ) (x : ι → ℝ) := (T^[h] f x - (∫ y, T^[h] f y ∂ν) - T^[h + 1] f x) * φ x
  have hp (h : ℕ) :
      Integrable (lh h) μ ∧ Integrable (rh h) μ ∧
        (∫ x, lh h x ∂μ) = ∫ x, rh h x ∂μ := by
    simpa only [lh, rh, Function.iterate_succ_apply'] using tilted_step m hP hW hD hB
      (hM h).1 (hM h).2 hφ (by simpa only [Function.iterate_succ_apply'] using (hM (h + 1)).2)
  have hl : l = fun x => ∑ h ∈ range (J + 1), lh h x := by
    funext x
    simp only [l, lh, u, mul_sum]
    exact sum_comm
  have hr : r = fun x => ∑ h ∈ range (J + 1), rh h x := by
    funext x
    have ht := sum_range_sub' (fun h => T^[h] f x) (J + 1)
    simp only [sum_sub_distrib, Function.iterate_zero, id_eq] at ht
    simp only [r, rh, c, ε, ← sum_mul, sum_sub_distrib]
    linear_combination -(φ x) * ht
  rw [hl, hr]
  refine ⟨integrable_finsetSum _ (fun h _ => (hp h).1),
    integrable_finsetSum _ (fun h _ => (hp h).2.1), ?_⟩
  rw [integral_finsetSum _ (fun h _ => (hp h).1), integral_finsetSum _ (fun h _ => (hp h).2.1)]
  exact sum_congr rfl fun h _ => (hp h).2.2

end GaussianInverse

open GaussianInverse

theorem GaussianNeumannInverse.proof : GaussianNeumannInverse.Stmt := by
  intro ι _ _ P m W f A D B J hP hAn _ hBn hW hD hB hf hA μ G T u ε K
  let ν := gaussianCoords m P
  have hei : Integrable (fun x => exp (-W x)) ν :=
    integrable_of_bound hW.continuous.measurable.neg.exp (exp_bound hD)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hei
  have hit : ∀ h, Measurable (T^[h] f) ∧ ∀ x, |T^[h] f x| ≤ A * K ^ h :=
    iterate_bound hP m hW hB hBn hAn hf hA
  have hK : 0 ≤ K := sum_nonneg fun i _ => by have := hBn i; positivity
  have hg (h : ℕ) := GaussianWeakInverse.proof P m (T^[h] f) (A * K ^ h) hP
    (by positivity) (hit h).1 (hit h).2
  have hu : Measurable u := measurable_pi_iff.2 fun i =>
    Finset.measurable_sum _ fun h _ => (measurable_pi_apply i).comp (hg h).2.1
  have hi : Integrable f μ := integrable_of_bound hf hA
  have hε : Integrable ε μ := integrable_of_bound (hit _).1 (hit _).2
  refine ⟨hμ, hu, hi, hε, (hit _).2, fun z i => ?_, ?_⟩
  · have hb (h : ℕ) : |G (T^[h] f) z i| ≤ A * K ^ h * (π / 2 * sqrt (P i i)) :=
      ((hg h).2.2.1 z i).trans_eq (by ring)
    simpa only [u, Function.iterate_zero, id_eq, ← mul_assoc] using
      correction_bound (g := fun h => G (T^[h] f) z i) hb J
  · intro φ hφ l r
    let c := ∑ h ∈ range (J + 1), ∫ x, T^[h] f x ∂ν
    have hp (ψ : (ι → ℝ) → ℝ) (hψ : IsGaussianWeakTest ψ) :=
      finite_pairing hP m J hW hD hB (f := f) hψ (fun h => A * K ^ h) hit
    have hone : IsGaussianWeakTest (fun _ : ι → ℝ => 1) := by
      refine ⟨contDiff_const, 1, 0, fun x => ?_⟩
      simp
    have hc := (hp _ hone).2.2
    change (∫ x, ∑ i, coordDeriv i (fun _ : ι → ℝ => 1) x * u x i ∂μ) =
      ∫ x, (f x - c - ε x) * 1 ∂μ at hc
    have hzero (i : ι) (x : ι → ℝ) : coordDeriv i (fun _ : ι → ℝ => 1) x = 0 := by
      simp [coordDeriv]
    simp only [hzero, zero_mul, sum_const_zero, integral_zero, mul_one] at hc
    have hic : Integrable (fun x => f x - c) μ := hi.sub (integrable_const c)
    rw [integral_sub hic hε, integral_sub hi (integrable_const c),
      integral_const, probReal_univ, one_smul] at hc
    have hc' : c = (∫ x, f x ∂μ) - ∫ x, ε x ∂μ := by linarith
    obtain ⟨hl, hr, he⟩ := hp φ hφ
    have er : r = fun x => (f x - c - ε x) * φ x := by
      funext x
      dsimp only [r]
      rw [hc']
      ring
    rw [er]
    exact ⟨hl, hr, he⟩

end SigmaModel.Bg
