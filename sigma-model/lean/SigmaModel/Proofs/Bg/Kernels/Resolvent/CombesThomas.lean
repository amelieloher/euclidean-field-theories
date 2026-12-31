module

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SigmaModel.Proofs.Bg.Kernels.Resolvent.Coercive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Combes–Thomas bounds

`CombesThomas` at L867, L1179–L1183 and L6670. `SymmetricCombesThomas` at L2334–L2339.
`LatticeCombesThomas` gives the infinite-volume estimate used at L867.
Ported from balaban-lean, `Balaban/Green/CombesThomas.lean`, Apache-2.0.

-/

public section

open Matrix Finset
open scoped BigOperators

namespace SigmaModel.Bg

open Resolvent

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugation of a matrix by the diagonal weight `exp (a x)`: entries
`exp (a x - a y) * B x y`. -/
private noncomputable def conjMat (a : ι → ℝ) (B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun x y => ((Real.exp (a x - a y) : ℝ) : ℂ) * B x y

omit [Fintype ι] [DecidableEq ι] in
private lemma conjMat_add (a : ι → ℝ) (B C : Matrix ι ι ℂ) :
    conjMat a (B + C) = conjMat a B + conjMat a C := by
  ext x y; simp [conjMat, mul_add]

omit [Fintype ι] in
private lemma conjMat_one (a : ι → ℝ) : conjMat a (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [conjMat]
  · simp [conjMat, Matrix.one_apply_ne h]

omit [Fintype ι] in
private lemma conjMat_smul_one (a : ι → ℝ) (t : ℂ) :
    conjMat a (t • (1 : Matrix ι ι ℂ)) = t • 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [conjMat]
  · simp [conjMat, Matrix.one_apply_ne h]

omit [DecidableEq ι] in
private lemma conjMat_mul (a : ι → ℝ) (B G : Matrix ι ι ℂ) :
    conjMat a (B * G) = conjMat a B * conjMat a G := by
  ext x z
  simp only [conjMat, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : Real.exp (a x - a z) = Real.exp (a x - a y) * Real.exp (a y - a z) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; push_cast; ring

/-- Elementary estimate behind the conjugation error: if `|s| ≤ ε d` and `ε ≤ δ₀ / 2`, then
`|exp s - 1| * nA ≤ (4 c₀ ε / δ₀) exp (-(δ₀/4) d)` whenever `nA ≤ c₀ exp (-δ₀ d)`. -/
private lemma conj_error_bound {c₀ δ₀ ε d s nA : ℝ} (hc : 0 ≤ c₀) (hδ : 0 < δ₀) (hε : 0 ≤ ε)
    (hε2 : ε ≤ δ₀ / 2) (hd : 0 ≤ d) (hs : |s| ≤ ε * d) (hnA : 0 ≤ nA)
    (hA : nA ≤ c₀ * Real.exp (-δ₀ * d)) :
    |Real.exp s - 1| * nA ≤ (4 * c₀ * ε / δ₀) * Real.exp (-(δ₀ / 4) * d) := by
  have hεd : 0 ≤ ε * d := mul_nonneg hε hd
  have hs' := abs_le.1 hs
  have h1 : |Real.exp s - 1| ≤ Real.exp (ε * d) - 1 := by
    rw [abs_le]
    constructor
    · have a1 := Real.add_one_le_exp (-(ε * d))
      have a2 := Real.add_one_le_exp (ε * d)
      have a3 : Real.exp (-(ε * d)) ≤ Real.exp s := Real.exp_le_exp.2 (by linarith)
      linarith
    · have := Real.exp_le_exp.2 hs'.2
      linarith
  have h2 : Real.exp (ε * d) - 1 ≤ ε * d * Real.exp (ε * d) := by
    have a1 := Real.add_one_le_exp (-(ε * d))
    have a2 : Real.exp (-(ε * d)) * Real.exp (ε * d) = 1 := by
      rw [← Real.exp_add]; simp
    have a3 := Real.exp_pos (ε * d)
    nlinarith
  have e1 : Real.exp (ε * d) * Real.exp (-δ₀ * d) ≤ Real.exp (-(δ₀ / 2) * d) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  have e2 : d * Real.exp (-(δ₀ / 2) * d) ≤ (4 / δ₀) * Real.exp (-(δ₀ / 4) * d) := by
    have a1 := Real.add_one_le_exp (δ₀ / 4 * d)
    have a2 : d ≤ (4 / δ₀) * Real.exp (δ₀ / 4 * d) := by
      have : d = (4 / δ₀) * (δ₀ / 4 * d) := by field_simp
      nlinarith [div_pos (by norm_num : (0:ℝ) < 4) hδ]
    have a3 : Real.exp (δ₀ / 4 * d) * Real.exp (-(δ₀ / 2) * d) = Real.exp (-(δ₀ / 4) * d) := by
      rw [← Real.exp_add]; ring_nf
    calc d * Real.exp (-(δ₀ / 2) * d)
        ≤ ((4 / δ₀) * Real.exp (δ₀ / 4 * d)) * Real.exp (-(δ₀ / 2) * d) :=
          mul_le_mul_of_nonneg_right a2 (Real.exp_pos _).le
      _ = (4 / δ₀) * Real.exp (-(δ₀ / 4) * d) := by rw [mul_assoc, a3]
  have hexp := (Real.exp_pos (ε * d)).le
  calc |Real.exp s - 1| * nA ≤ (ε * d * Real.exp (ε * d)) * (c₀ * Real.exp (-δ₀ * d)) :=
        mul_le_mul (h1.trans h2) hA hnA (by positivity)
    _ = ε * c₀ * (d * (Real.exp (ε * d) * Real.exp (-δ₀ * d))) := by ring
    _ ≤ ε * c₀ * (d * Real.exp (-(δ₀ / 2) * d)) := by
        gcongr
    _ ≤ ε * c₀ * ((4 / δ₀) * Real.exp (-(δ₀ / 4) * d)) := by gcongr
    _ = (4 * c₀ * ε / δ₀) * Real.exp (-(δ₀ / 4) * d) := by ring

private lemma combesThomasRate_pos {c₀ δ₀ γ₀ κ : ℝ} (hc : 0 ≤ c₀) (hδ : 0 < δ₀)
    (hγ : 0 < γ₀) (hκ : 0 ≤ κ) :
    0 < combesThomasRate c₀ δ₀ γ₀ κ := by
  unfold combesThomasRate
  have : 0 < 4 * c₀ * κ / δ₀ + 1 := by positivity
  exact lt_min (by positivity) (by positivity)

private lemma combesThomasRate_le_half {c₀ δ₀ γ₀ κ : ℝ} :
    combesThomasRate c₀ δ₀ γ₀ κ ≤ δ₀ / 2 := min_le_left _ _

private lemma combesThomasRate_mul_le {c₀ δ₀ γ₀ κ : ℝ} (hc : 0 ≤ c₀) (hδ : 0 < δ₀)
    (hγ : 0 < γ₀) (hκ : 0 ≤ κ) :
    combesThomasRate c₀ δ₀ γ₀ κ * (4 * c₀ * κ / δ₀) ≤ γ₀ / 2 := by
  set M := 4 * c₀ * κ / δ₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have h := min_le_right (δ₀ / 2) (γ₀ / (2 * (M + 1)))
  calc combesThomasRate c₀ δ₀ γ₀ κ * M ≤ (γ₀ / (2 * (M + 1))) * M := by
        exact mul_le_mul_of_nonneg_right h hM0
    _ = γ₀ / 2 * (M / (M + 1)) := by field_simp
    _ ≤ γ₀ / 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = γ₀ / 2 := mul_one _

variable [PseudoMetricSpace ι]

omit [DecidableEq ι] in
/-- Conjugating a decaying coercive matrix by `exp (ε dist x y₀)` keeps half of its
coercivity, for `ε` as in `combesThomasRate`. -/
private theorem isKernelCoercive_conjMat {A : Matrix ι ι ℂ} {c₀ δ₀ γ₀ κ : ℝ}
    (hc : 0 ≤ c₀) (hδ : 0 < δ₀) (hA : ∀ x y, ‖A x y‖ ≤ c₀ * Real.exp (-δ₀ * dist x y))
    (hK : ∀ x : ι, ∑ y, Real.exp (-(δ₀ / 4) * dist x y) ≤ κ)
    (hcoer : IsKernelCoercive A γ₀) {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ δ₀ / 2)
    (hεM : ε * (4 * c₀ * κ / δ₀) ≤ γ₀ / 2) (y₀ : ι) :
    IsKernelCoercive (conjMat (fun x => ε * dist x y₀) A) (γ₀ / 2) := by
  set D : Matrix ι ι ℂ := Matrix.of fun x y =>
    (((Real.exp (ε * dist x y₀ - ε * dist y y₀) - 1 : ℝ)) : ℂ) * A x y with hD
  have hsplit : conjMat (fun x => ε * dist x y₀) A = A + D := by
    ext x y; simp only [conjMat, hD, Matrix.add_apply, Matrix.of_apply]; push_cast; ring
  set E : ι → ι → ℝ := fun x y => (4 * c₀ * ε / δ₀) * Real.exp (-(δ₀ / 4) * dist x y) with hE
  have hDE : ∀ x y, ‖D x y‖ ≤ E x y := by
    intro x y
    simp only [hD, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine conj_error_bound hc hδ hε hε2 dist_nonneg ?_ (norm_nonneg _) (hA x y)
    have := abs_dist_sub_le x y y₀
    rw [← mul_sub, abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left this hε
  have hS : ∀ x, ∑ y, E x y ≤ γ₀ / 2 := by
    intro x
    simp only [hE, ← Finset.mul_sum]
    have h0 : 0 ≤ 4 * c₀ * ε / δ₀ := by positivity
    calc (4 * c₀ * ε / δ₀) * ∑ y, Real.exp (-(δ₀ / 4) * dist x y)
        ≤ (4 * c₀ * ε / δ₀) * κ := mul_le_mul_of_nonneg_left (hK x) h0
      _ = ε * (4 * c₀ * κ / δ₀) := by ring
      _ ≤ γ₀ / 2 := hεM
  have hS' : ∀ y, ∑ x, E x y ≤ γ₀ / 2 := by
    intro y
    have := hS y
    simpa only [hE, dist_comm] using this
  intro v
  change (γ₀ / 2) * sqNorm v ≤ reQuad _ v
  rw [hsplit, reQuad_add]
  have h1 : γ₀ * sqNorm v ≤ reQuad A v := hcoer v
  have h2 := reQuad_ge_of_entry_bound D E hDE hS hS' v
  linarith

private theorem shifted_inverse_decay {A : Matrix ι ι ℂ} {γ t ε : ℝ}
    (hγ : 0 < γ) (ht : 0 ≤ t) (hcoer : IsKernelCoercive A γ)
    (hconj : ∀ y₀, IsKernelCoercive (conjMat (fun x => ε * dist x y₀) A) (γ / 2)) :
    let B := A + (t : ℂ) • (1 : Matrix ι ι ℂ)
    IsUnit B ∧ ∀ x y, ‖B⁻¹ x y‖ ≤ 2 * (γ + t)⁻¹ * Real.exp (-ε * dist x y) := by
  dsimp only
  have hU := isUnit_of_isCoercive (by linarith : 0 < γ + t) (coercive_add_shift hcoer t)
  refine ⟨hU, fun x y₀ => ?_⟩
  set a : ι → ℝ := fun x => ε * dist x y₀ with ha
  set B := A + (t : ℂ) • (1 : Matrix ι ι ℂ) with hB
  set G := B⁻¹ with hG
  have hBG : B * G = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  have hcB : conjMat a B = conjMat a A + (t : ℂ) • 1 := by
    rw [hB, conjMat_add, conjMat_smul_one]
  have hcoer2 : IsKernelCoercive (conjMat a B) (γ / 2 + t) := by
    rw [hcB]
    exact coercive_add_shift (hconj y₀) t
  have hprod : conjMat a B * conjMat a G = 1 := by
    rw [← conjMat_mul, hBG, conjMat_one]
  have hb := norm_entry_le_of_mul_eq_one (by linarith) hcoer2 hprod x y₀
  have hy0 : a y₀ = 0 := by simp [ha]
  simp only [conjMat, Matrix.of_apply, hy0, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  have hexp : Real.exp (-ε * dist x y₀) * Real.exp (a x) = 1 := by
    rw [← Real.exp_add]; simp [ha]
  have h3 : ‖G x y₀‖ ≤ (γ / 2 + t)⁻¹ * Real.exp (-ε * dist x y₀) := by
    have hp := Real.exp_pos (a x)
    have h5 : ‖G x y₀‖ = (Real.exp (a x) * ‖G x y₀‖) * Real.exp (-ε * dist x y₀) := by
      linear_combination (-‖G x y₀‖) * hexp
    calc ‖G x y₀‖ = (Real.exp (a x) * ‖G x y₀‖) * Real.exp (-ε * dist x y₀) := h5
      _ ≤ (γ / 2 + t)⁻¹ * Real.exp (-ε * dist x y₀) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  have h4 : (γ / 2 + t)⁻¹ ≤ 2 * (γ + t)⁻¹ := by
    rw [show 2 * (γ + t)⁻¹ = (γ / 2 + t / 2)⁻¹ by field_simp]
    apply inv_anti₀ (by positivity); linarith
  calc ‖G x y₀‖ ≤ (γ / 2 + t)⁻¹ * Real.exp (-ε * dist x y₀) := h3
    _ ≤ 2 * (γ + t)⁻¹ * Real.exp (-ε * dist x y₀) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

theorem CombesThomas.proof : CombesThomas.Stmt := by
  intro C δ γ κ hC hδ hγ hκ
  have hpos := combesThomasRate_pos hC hδ hγ hκ
  refine ⟨hpos, ?_⟩
  intro ι _ _ _ A hA hK hcoer t ht
  exact shifted_inverse_decay hγ ht hcoer
    (isKernelCoercive_conjMat hC hδ hA hK hcoer hpos.le combesThomasRate_le_half
      (combesThomasRate_mul_le hC hδ hγ hκ))

private lemma cosh_sub_one_le (s : ℝ) :
    0 ≤ Real.cosh s - 1 ∧ Real.cosh s - 1 ≤ |s| ^ 2 * Real.exp |s| := by
  have hn := Real.one_le_cosh s
  refine ⟨sub_nonneg.mpr hn, ?_⟩
  rw [← Real.cosh_abs s, Real.cosh_eq, Real.exp_neg]
  set u := |s|
  have hu : 0 ≤ u := abs_nonneg _
  have hp := Real.exp_pos u
  have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  have hmul : Real.exp u * (Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hfirst : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := Real.add_one_le_exp (-u)
    rw [Real.exp_neg] at h
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  refine le_of_not_gt fun hgt => ?_
  have hgt' := mul_lt_mul_of_pos_right hgt hp
  have hs := mul_le_mul hfirst hfirst (sub_nonneg.mpr he) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (Real.exp u))]

private noncomputable def symmetricError (a : ι → ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun x y => ((Real.cosh (a x - a y) - 1 : ℝ) : ℂ) * A x y

omit [DecidableEq ι] [PseudoMetricSpace ι] in
private lemma reQuad_conj (a : ι → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (v : ι → ℂ) :
    reQuad (conjMat a A) v = reQuad A v + reQuad (symmetricError a A) v := by
  rw [← reQuad_add]
  let term (x y : ι) := star (v x) * A x y * v y
  have hterm (x y : ι) : (term x y).re = (term y x).re := by
    have h : star (term x y) = term y x := by
      simp only [term, star_mul, star_star, hA.apply y x]
      ring
    rw [← h]
    exact (Complex.conj_re _).symm
  have hre (T : Matrix ι ι ℂ) :
      reQuad T v = ∑ x, ∑ y, (star (v x) * (T x y * v y)).re := by
    simp [reQuad, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
  have hconj : reQuad (conjMat a A) v =
      ∑ x, ∑ y, Real.exp (a x - a y) * (term x y).re := by
    rw [hre]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show star (v x) * (conjMat a A x y * v y) =
      (Real.exp (a x - a y) : ℂ) * term x y by simp [conjMat, term]; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hswap : reQuad (conjMat a A) v =
      ∑ x, ∑ y, Real.exp (a y - a x) * (term x y).re := by
    rw [hconj, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [← hterm x y]
  have hsym : reQuad (A + symmetricError a A) v =
      ∑ x, ∑ y, Real.cosh (a x - a y) * (term x y).re := by
    rw [hre]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show star (v x) * ((A + symmetricError a A) x y * v y) =
      (Real.cosh (a x - a y) : ℂ) * term x y by
        simp [symmetricError, term]
        ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hsym]
  simp_rw [Real.cosh_eq, neg_sub, add_div, add_mul, div_mul_eq_mul_div,
    sum_add_distrib, ← Finset.sum_div, ← hconj, ← hswap]
  ring

omit [DecidableEq ι] in
private lemma symmetric_conj_coercive {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {a γ M c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcM : c ^ 2 * M ≤ γ / 2)
    (hcoer : IsKernelCoercive A γ)
    (hM : ∀ x, ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * ‖A x y‖ ≤ M) (z : ι) :
    IsKernelCoercive (conjMat (fun x => c * dist x z) A) (γ / 2) := by
  let w (x : ι) := c * dist x z
  let E (x y : ι) := c ^ 2 * (dist x y ^ 2 * Real.exp (a * dist x y) * ‖A x y‖)
  have hnorm (x y : ι) : ‖symmetricError w A x y‖ ≤ E x y := by
    have hd : |w x - w y| ≤ c * dist x y := by
      dsimp [w]
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y z) hc
    have he : Real.exp |w x - w y| ≤ Real.exp (a * dist x y) :=
      Real.exp_le_exp.mpr (hd.trans (mul_le_mul_of_nonneg_right hca dist_nonneg))
    obtain ⟨h0, h1⟩ := cosh_sub_one_le (w x - w y)
    simp only [symmetricError, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h0]
    calc
      _ ≤ ((c * dist x y) ^ 2 * Real.exp (a * dist x y)) * ‖A x y‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact h1.trans (mul_le_mul (by gcongr) he (by positivity) (by positivity))
      _ = E x y := by unfold E; ring
  have hrow (x : ι) : ∑ y, E x y ≤ γ / 2 := by
    simp only [E, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hM x) (sq_nonneg c)).trans hcM
  have hsym (x y : ι) : E x y = E y x := by
    have hn : ‖A x y‖ = ‖A y x‖ := by rw [← hA.apply x y, norm_star]
    simp only [E, dist_comm x y, hn]
  have hcol (y : ι) : ∑ x, E x y ≤ γ / 2 := by
    rw [Finset.sum_congr rfl (fun x _ => hsym x y)]
    exact hrow y
  intro v
  change (γ / 2) * sqNorm v ≤ reQuad (conjMat w A) v
  rw [reQuad_conj w hA]
  have hq : γ * sqNorm v ≤ reQuad A v := hcoer v
  have hd := reQuad_ge_of_entry_bound (symmetricError w A) E hnorm hrow hcol v
  linarith

theorem SymmetricCombesThomas.proof : SymmetricCombesThomas.Stmt := by
  intro a γ M ha hγ hM c
  have hD : 0 < 2 * (M + 1) := by positivity
  have harg : 0 < γ / (2 * (M + 1)) := div_pos hγ hD
  have hc : 0 < c := lt_min ha (Real.sqrt_pos.2 harg)
  refine ⟨hc, ?_⟩
  intro ι _ _ _ A hA hcoer hmoment t ht
  have hc2 : c ^ 2 ≤ γ / (2 * (M + 1)) := by
    calc
      c ^ 2 ≤ (Real.sqrt (γ / (2 * (M + 1)))) ^ 2 := by
        gcongr
        exact min_le_right _ _
      _ = _ := Real.sq_sqrt harg.le
  have hsmall : c ^ 2 * M ≤ γ / 2 := by
    have h := (le_div_iff₀ hD).mp hc2
    nlinarith [sq_nonneg c]
  exact shifted_inverse_decay hγ ht hcoer
    (symmetric_conj_coercive hA hc.le (min_le_left _ _) hsmall hcoer hmoment)

end Finite


private lemma lattice_inverse_unique {ι : Type} [DecidableEq ι] [PseudoMetricSpace ι]
    {C δ κ c T t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hc : 0 < c) (hT : 0 ≤ T)
    {A G : ι → ι → ℂ}
    (hA : ∀ x y, ‖A x y‖ ≤ C * Real.exp (-δ * dist x y))
    (hball : ∀ x : ι, Summable (fun y => Real.exp (-(δ / 4) * dist x y)) ∧
      (∑' y, Real.exp (-(δ / 4) * dist x y)) ≤ κ)
    (hGn : ∀ x y, ‖G x y‖ ≤ T * Real.exp (-c * dist x y))
    (eqR : ∀ x z, (∑' y, G x y * A y z) + t * G x z = if x = z then 1 else 0)
    (hε : ∀ ε : ℝ, 0 < ε → ∀ x : ι, Summable fun y => Real.exp (-ε * dist x y))
    (G' : ι → ι → ℂ) (M : ℝ) (hM : ∀ x y, ‖G' x y‖ ≤ M)
    (hG' : ∀ x z, (∑' y, A x y * G' y z) + t * G' x z = if x = z then 1 else 0) :
    G' = G := by
  let b (x y : ι) := T * Real.exp (-c * dist x y)
  funext x z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x z)
  have hAs : ∀ y : ι, Summable fun w => C * Real.exp (-δ * dist y w) :=
    fun y => (hε δ hδ y).mul_left C
  have hAt : ∀ y : ι, (∑' w, C * Real.exp (-δ * dist y w)) ≤ C * κ := by
    intro y
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hball y).2) hC
    refine (hε δ hδ y).tsum_le_tsum (fun w => Real.exp_le_exp.2 ?_) (hball y).1
    nlinarith [dist_nonneg (x := y) (y := w)]
  have hbs : Summable fun y => b x y := (hε c hc x).mul_left _
  have hF : Summable fun p : ι × ι => G x p.1 * A p.1 p.2 * G' p.2 z := by
    have hmaj : Summable fun p : ι × ι => b x p.1 * (C * Real.exp (-δ * dist p.1 p.2)) * M := by
      have hnn : 0 ≤ fun p : ι × ι => b x p.1 * (C * Real.exp (-δ * dist p.1 p.2)) * M := by
        intro p; simp only [b, Pi.zero_apply]; positivity
      refine (summable_prod_of_nonneg hnn).2 ⟨fun y => ((hAs y).mul_left (b x y)).mul_right M, ?_⟩
      refine (hbs.mul_right (C * κ * M)).of_nonneg_of_le
        (fun y => tsum_nonneg fun w => hnn (y, w)) fun y => ?_
      have h0 : 0 ≤ b x y := by simp only [b]; positivity
      change (∑' w, b x y * (C * Real.exp (-δ * dist y w)) * M) ≤ b x y * (C * κ * M)
      rw [tsum_mul_right, tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hAt y) hM0) h0
    refine Summable.of_norm_bounded hmaj fun p => ?_
    rw [norm_mul, norm_mul]
    have h0 : 0 ≤ b x p.1 := by simp only [b]; positivity
    exact mul_le_mul (mul_le_mul (hGn _ _) (hA _ _) (norm_nonneg _) h0) (hM _ _)
      (norm_nonneg _) (by positivity)
  have hGG : Summable fun w => G x w * G' w z := by
    refine Summable.of_norm_bounded (hbs.mul_right M) fun w => ?_
    rw [norm_mul]
    exact mul_le_mul (hGn _ _) (hM _ _) (norm_nonneg _) (by simp only [b]; positivity)
  have h1 : (∑' w, ∑' y, G x y * A y w * G' w z) = ∑' y, ∑' w, G x y * A y w * G' w z :=
    (Summable.tsum_comm (f := fun y w => G x y * A y w * G' w z) hF)
  have hl : (∑' w, ∑' y, G x y * A y w * G' w z) = G' x z - t * ∑' w, G x w * G' w z := by
    have h2 : ∀ w, (∑' y, G x y * A y w * G' w z) =
        (if x = w then G' w z else 0) - t * (G x w * G' w z) := by
      intro w
      rw [tsum_mul_right, eq_sub_of_add_eq (eqR x w)]
      split_ifs <;> ring
    simp_rw [h2]
    rw [Summable.tsum_sub (summable_of_ne_finset_zero (s := {x}) fun w hw => by
      rw [ite_eq_right (fun h => hw (by simp [h]))]) (hGG.mul_left _), tsum_mul_left]
    congr 1
    rw [tsum_eq_single x fun w hw => ite_eq_right (Ne.symm hw), ite_eq_left rfl]
  have hr : (∑' y, ∑' w, G x y * A y w * G' w z) = G x z - t * ∑' w, G x w * G' w z := by
    have h2 : ∀ y, (∑' w, G x y * A y w * G' w z) =
        (if y = z then G x y else 0) - t * (G x y * G' y z) := by
      intro y
      simp_rw [mul_assoc]
      rw [tsum_mul_left, eq_sub_of_add_eq (hG' y z)]
      split_ifs <;> ring
    simp_rw [h2]
    rw [Summable.tsum_sub (summable_of_ne_finset_zero (s := {z}) fun w hw => by
      rw [ite_eq_right (fun h => hw (by simp [h]))]) (hGG.mul_left _), tsum_mul_left]
    congr 1
    rw [tsum_eq_single z fun w hw => ite_eq_right hw, ite_eq_left rfl]
  rw [hl, hr] at h1
  exact sub_left_injective h1


theorem LatticeCombesThomas.proof : LatticeCombesThomas.Stmt := by
  intro C δ γ κ hC hδ hγ hκ ι _ _ A hA hball hco t ht
  classical
  obtain ⟨hc, hfin⟩ := CombesThomas.proof C δ γ κ hC hδ hγ hκ
  set c := combesThomasRate C δ γ κ
  set b : ι → ι → ℝ := fun x y => 2 * (γ + t)⁻¹ * Real.exp (-c * dist x y) with hb
  let As : (s : Finset ι) → Matrix s s ℂ := fun s => Matrix.of fun x y : s => A x y
  have hs := fun s : Finset ι => hfin s (As s) (fun x y => hA x y) (fun x => by
    refine le_trans ?_ (hball x).2
    change ∑ y : s, Real.exp (-(δ / 4) * dist (x : ι) (y : ι)) ≤ _
    rw [Finset.sum_coe_sort s (fun y => Real.exp (-(δ / 4) * dist (x : ι) y))]
    exact (hball x).1.sum_le_tsum s fun _ _ => (Real.exp_pos _).le) (hco s) t ht
  let Bs : (s : Finset ι) → Matrix s s ℂ := fun s => As s + (t : ℂ) • (1 : Matrix s s ℂ)
  let Gs : Finset ι → ι → ι → ℂ := fun s x z =>
    if h : x ∈ s ∧ z ∈ s then (Bs s)⁻¹ ⟨x, h.1⟩ ⟨z, h.2⟩ else 0
  have hGb : ∀ s x z, ‖Gs s x z‖ ≤ b x z := by
    intro s x z
    simp only [Gs]
    split_ifs with h
    · exact (hs s).2 ⟨x, h.1⟩ ⟨z, h.2⟩
    · simp only [norm_zero, hb]; positivity
  have hbM : ∀ x z, b x z ≤ 2 * (γ + t)⁻¹ := fun x z => by
    simp only [hb]
    have : Real.exp (-c * dist x z) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [dist_nonneg (x := x) (y := z)])
    exact mul_le_of_le_one_right (by positivity) this
  -- the finite equations, written with sums over the whole index type
  have hsum : ∀ (s : Finset ι) (F : ι → ℂ), (∀ y ∉ s, F y = 0) → ∑' y, F y = ∑ y : s, F y := by
    intro s F hF
    rw [tsum_eq_sum hF, Finset.sum_coe_sort s F]
  have hL : ∀ (s : Finset ι) (x z : ι), x ∈ s → z ∈ s →
      (∑' y, A x y * Gs s y z) + t * Gs s x z = if x = z then 1 else 0 := by
    intro s x z hx hz
    have hmat := Matrix.mul_nonsing_inv (Bs s) ((Matrix.isUnit_iff_isUnit_det _).1 (hs s).1)
    have h1 := congrFun (congrFun hmat ⟨x, hx⟩) ⟨z, hz⟩
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
    rw [hsum s _ fun y hy => by simp [Gs, hy]]
    simp only [Subtype.mk.injEq] at h1
    rw [← h1]
    congr 1
    · exact Finset.sum_congr rfl fun y _ => by simp [Gs, hz, As]
    · simp [Gs, hx, hz]
  have hR : ∀ (s : Finset ι) (x z : ι), x ∈ s → z ∈ s →
      (∑' y, Gs s x y * A y z) + t * Gs s x z = if x = z then 1 else 0 := by
    intro s x z hx hz
    have hmat := Matrix.nonsing_inv_mul (Bs s) ((Matrix.isUnit_iff_isUnit_det _).1 (hs s).1)
    have h1 := congrFun (congrFun hmat ⟨x, hx⟩) ⟨z, hz⟩
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
    rw [hsum s _ fun y hy => by simp [Gs, hy]]
    simp only [Subtype.mk.injEq] at h1
    rw [← h1]
    congr 1
    · exact Finset.sum_congr rfl fun y _ => by simp [Gs, hx, As]
    · simp [Gs, hx, hz]
  -- the limit along an ultrafilter
  let U : Ultrafilter (Finset ι) := Ultrafilter.of Filter.atTop
  have hU : (U : Filter (Finset ι)) ≤ Filter.atTop := Ultrafilter.of_le _
  have hlim : ∀ x z, ∃ g, Filter.Tendsto (fun s => Gs s x z) U (nhds g) := by
    intro x z
    obtain ⟨g, -, hg⟩ := (isCompact_closedBall (0 : ℂ) (b x z)).ultrafilter_le_nhds
      (U.map fun s => Gs s x z) (by
        rw [Filter.le_principal_iff]
        have : ∀ᶠ s in (U : Filter (Finset ι)), Gs s x z ∈ Metric.closedBall (0 : ℂ) (b x z) :=
          Filter.Eventually.of_forall fun s => mem_closedBall_zero_iff.2 (hGb s x z)
        exact this)
    exact ⟨g, hg⟩
  choose G hG using hlim
  have hGn : ∀ x z, ‖G x z‖ ≤ b x z := fun x z =>
    le_of_tendsto (hG x z).norm (Filter.Eventually.of_forall fun s => hGb s x z)
  have hev : ∀ x z : ι, ∀ᶠ s in (U : Filter (Finset ι)), x ∈ s ∧ z ∈ s := fun x z =>
    hU ((Filter.eventually_ge_atTop {x, z}).mono fun s hs => ⟨hs (by simp), hs (by simp)⟩)
  have hexp : ∀ x : ι, Summable fun y => C * Real.exp (-δ * dist x y) * (2 * (γ + t)⁻¹) := fun x =>
    (((hball x).1.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun y =>
      Real.exp_le_exp.2 (by nlinarith [dist_nonneg (x := x) (y := y)])).mul_left C).mul_right _
  have hdL : ∀ (g : ι → ι → ℂ), (∀ x z, ‖g x z‖ ≤ b x z) → ∀ x z y,
      ‖A x y * g y z‖ ≤ C * Real.exp (-δ * dist x y) * (2 * (γ + t)⁻¹) := by
    intro g hg x z y
    rw [norm_mul]
    exact mul_le_mul (hA x y) ((hg y z).trans (hbM y z)) (norm_nonneg _) (by positivity)
  have hdR : ∀ (g : ι → ι → ℂ), (∀ x z, ‖g x z‖ ≤ b x z) → ∀ x z y,
      ‖g x y * A y z‖ ≤ C * Real.exp (-δ * dist z y) * (2 * (γ + t)⁻¹) := by
    intro g hg x z y
    rw [norm_mul, mul_comm, dist_comm z y]
    exact mul_le_mul (hA y z) ((hg x y).trans (hbM x y)) (norm_nonneg _) (by positivity)
  have eqL : ∀ x z, (∑' y, A x y * G y z) + t * G x z = if x = z then 1 else 0 := by
    intro x z
    have h1 : Filter.Tendsto (fun s => (∑' y, A x y * Gs s y z) + t * Gs s x z) U
        (nhds ((∑' y, A x y * G y z) + t * G x z)) :=
      (tendsto_tsum_of_dominated_convergence (hexp x) (fun y => (hG y z).const_mul (A x y))
        (Filter.Eventually.of_forall fun s y => hdL (Gs s) (hGb s) x z y)).add
          ((hG x z).const_mul _)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr'
      ((hev x z).mono fun s h => (hL s x z h.1 h.2).symm))
  have eqR : ∀ x z, (∑' y, G x y * A y z) + t * G x z = if x = z then 1 else 0 := by
    intro x z
    have h1 : Filter.Tendsto (fun s => (∑' y, Gs s x y * A y z) + t * Gs s x z) U
        (nhds ((∑' y, G x y * A y z) + t * G x z)) :=
      (tendsto_tsum_of_dominated_convergence (hexp z) (fun y => (hG x y).mul_const (A y z))
        (Filter.Eventually.of_forall fun s y => hdR (Gs s) (hGb s) x z y)).add
          ((hG x z).const_mul _)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr'
      ((hev x z).mono fun s h => (hR s x z h.1 h.2).symm))
  refine ⟨G, hGn,
    fun x z => ⟨(hexp x).of_nonneg_of_le (fun _ => norm_nonneg _) (hdL G hGn x z), eqL x z⟩,
    fun x z => ⟨(hexp z).of_nonneg_of_le (fun _ => norm_nonneg _) (hdR G hGn x z), eqR x z⟩, ?_⟩
  exact lattice_inverse_unique hC hδ hc (by positivity) hA hball hGn eqR

end SigmaModel.Bg
