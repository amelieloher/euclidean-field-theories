module

public import YMFlow.M456.Proofs.Filters.PolyAlg
public import YMFlow.M456.Statements.Local
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# x.filters: the values of the filters (e.filter), (e.filterdecay)

`(1 - cos t) F_j(t) = 1 - cos jt` for the Fejér sum `F_j(t) = j + 2Σ_{n<j}(j-n) cos nt` (13:167), hence
`χ_j(λ_* sin²(t/2)) = (sin(jt/2)/(j sin(t/2)))⁶`, and the bounds (e.filterdecay) (13:170-172).
-/

public section

noncomputable section

open Polynomial Real

namespace YMFlow.M456.Proofs.Filters

/-- The Fejér sum `F_j(t) = j + Σ_{n=1}^{j-1} 2(j-n) cos(nt)`. -/
private def fejer (j : ℕ) (t : ℝ) : ℝ :=
  j + ∑ n ∈ Finset.Icc 1 (j - 1), 2 * ((j : ℝ) - n) * cos (n * t)

private theorem Icc_succ (k : ℕ) (hk : 1 ≤ k) : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem dirichlet (t : ℝ) (j : ℕ) :
    (1 - cos t) * (1 + 2 * ∑ n ∈ Finset.Icc 1 j, cos (n * t)) = cos (j * t) - cos ((j + 1) * t) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Icc_succ (k + 1) (by omega), Finset.sum_insert (by simp), show k + 1 - 1 = k by omega]
    have e1 : ((k + 1 : ℕ) + 1 : ℝ) * t = ((k : ℝ) + 1) * t + t := by push_cast; ring
    have e2 : (k : ℝ) * t = ((k : ℝ) + 1) * t - t := by ring
    have h1 := cos_add (((k : ℝ) + 1) * t) t
    have h2 := cos_sub (((k : ℝ) + 1) * t) t
    rw [e1, h1]
    push_cast
    rw [e2, h2] at ih
    linear_combination ih

private theorem fejer_mul (t : ℝ) {j : ℕ} (hj : 1 ≤ j) : (1 - cos t) * fejer j t = 1 - cos (j * t) := by
  induction j, hj using Nat.le_induction with
  | base => simp [fejer]
  | succ k hk ih =>
    have hd := dirichlet t (k - 1)
    have hk' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
    rw [hk', show (k : ℝ) - 1 + 1 = k by ring] at hd
    have hs : fejer (k + 1) t = fejer k t + (1 + 2 * ∑ n ∈ Finset.Icc 1 (k - 1), cos (n * t)) +
        2 * cos (k * t) := by
      simp only [fejer]
      rw [show k + 1 - 1 = k by omega, Icc_succ k hk, Finset.sum_insert (by simp; omega)]
      have : ∑ n ∈ Finset.Icc 1 (k - 1), 2 * (((k + 1 : ℕ) : ℝ) - n) * cos (n * t) =
          ∑ n ∈ Finset.Icc 1 (k - 1), 2 * ((k : ℝ) - n) * cos (n * t) +
            2 * ∑ n ∈ Finset.Icc 1 (k - 1), cos (n * t) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring
      rw [this]; push_cast; ring
    rw [hs, mul_add, mul_add, ih, hd]
    have e1 : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by push_cast; ring
    have e2 : ((k : ℝ) - 1) * t = (k : ℝ) * t - t := by ring
    rw [e1, e2, cos_add, cos_sub]; ring

/-- The inner polynomial at `λ` is `j⁻² F_j(t)` when `cos t = 1 - 2λ/λ_*`. -/
private theorem innerP_eval_cos (lamStar : ℝ) (j : ℕ) (l t : ℝ) (ht : cos t = 1 - 2 / lamStar * l) :
    (innerP lamStar j).eval l = ((j : ℝ) ^ 2)⁻¹ * fejer j t := by
  simp only [innerP, eval_mul, eval_C, eval_add, eval_finsetSum, eval_comp, eval_sub, eval_one, eval_X]
  rw [← ht, fejer]
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  have := Chebyshev.T_real_cos t (n : ℤ)
  rw [Int.cast_natCast] at this
  rw [this]

private theorem one_sub_cos_eq (x : ℝ) : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
  have := cos_sq_add_sin_sq (x / 2)
  have h := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linear_combination -h - 2 * this

/-- (e.filter): `χ_j(λ_* sin²(t/2)) = (sin(jt/2)/(j sin(t/2)))⁶` for `0 < t ≤ π`. -/
theorem chiPoly_eval_sin (lamStar : ℝ) (hl : lamStar ≠ 0) (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht0 : 0 < t)
    (htπ : t ≤ π) :
    (chiPoly lamStar j).eval (lamStar * sin (t / 2) ^ 2) = (sin (j * t / 2) / (j * sin (t / 2))) ^ 6 := by
  have hs : sin (t / 2) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc : cos t = 1 - 2 / lamStar * (lamStar * sin (t / 2) ^ 2) := by
    have := one_sub_cos_eq t
    field_simp; linarith
  rw [chiPoly_eq, eval_pow, innerP_eval_cos lamStar j _ t hc]
  have hf := fejer_mul t hj
  rw [one_sub_cos_eq, one_sub_cos_eq, show (j : ℝ) * t / 2 = j * t / 2 from rfl] at hf
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hF : fejer j t = sin (j * t / 2) ^ 2 / sin (t / 2) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hs)]; linear_combination hf / 2
  rw [hF]; field_simp

/-- `F_j(t) = j² - Σ 2(j-n)(1 - cos nt)`. -/
private theorem fejer_eq (j : ℕ) (t : ℝ) :
    fejer j t = (j : ℝ) ^ 2 - ∑ n ∈ Finset.Icc 1 (j - 1), 2 * ((j : ℝ) - n) * (1 - cos (n * t)) := by
  have h1 := sum_Icc_sub j
  have h2 : ∑ n ∈ Finset.Icc 1 (j - 1), 2 * ((j : ℝ) - n) * (1 - cos (n * t)) =
      ∑ n ∈ Finset.Icc 1 (j - 1), 2 * ((j : ℝ) - n) -
        ∑ n ∈ Finset.Icc 1 (j - 1), 2 * ((j : ℝ) - n) * cos (n * t) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [h2, h1, fejer]; ring

/-- `0 ≤ j² - F_j(t) ≤ j⁴t²/2`. -/
private theorem fejer_bounds (j : ℕ) (t : ℝ) :
    fejer j t ≤ (j : ℝ) ^ 2 ∧ (j : ℝ) ^ 2 - fejer j t ≤ (j : ℝ) ^ 4 * t ^ 2 / 2 := by
  rw [fejer_eq]
  have hterm : ∀ n ∈ Finset.Icc 1 (j - 1), 0 ≤ 2 * ((j : ℝ) - n) * (1 - cos (n * t)) ∧
      2 * ((j : ℝ) - n) * (1 - cos (n * t)) ≤ 2 * ((j : ℝ) - n) * ((j : ℝ) ^ 2 * t ^ 2 / 2) := by
    intro n hn
    have := Finset.mem_Icc.mp hn
    have h : (n : ℝ) ≤ j := by exact_mod_cast (by omega : n ≤ j)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hjn : 0 ≤ 2 * ((j : ℝ) - n) := by linarith
    refine ⟨mul_nonneg hjn (by linarith [cos_le_one (n * t)]), mul_le_mul_of_nonneg_left ?_ hjn⟩
    have := one_sub_sq_div_two_le_cos (x := n * t)
    have hsq : ((n : ℝ) * t) ^ 2 ≤ (j : ℝ) ^ 2 * t ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn0 h 2) (sq_nonneg t)
    linarith
  have h0 := Finset.sum_nonneg fun n hn => (hterm n hn).1
  have h1 := Finset.sum_le_sum fun n hn => (hterm n hn).2
  rw [← Finset.sum_mul, sum_Icc_sub] at h1
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨by linarith, ?_⟩
  have : ((j : ℝ) ^ 2 - j) * ((j : ℝ) ^ 2 * t ^ 2 / 2) ≤ (j : ℝ) ^ 4 * t ^ 2 / 2 := by
    have : 0 ≤ (j : ℝ) * ((j : ℝ) ^ 2 * t ^ 2 / 2) := by positivity
    nlinarith
  linarith

/-- The values at `0 < λ ≤ λ_*`: with `u = χ_j(λ)^{1/3}`, `0 ≤ u ≤ 1`, `u ≤ 2 max(1,λ_*)/(1 + j²λ)`
and `1 - u ≤ π² j² λ/(2λ_*)`. -/
private theorem inner_bounds (lamStar : ℝ) (hl : 0 < lamStar) (j : ℕ) (hj : 1 ≤ j) (l : ℝ) (hl0 : 0 < l)
    (hll : l ≤ lamStar) :
    0 ≤ (innerP lamStar j).eval l ∧ (innerP lamStar j).eval l ≤ 1 ∧
    (innerP lamStar j).eval l * (1 + (j : ℝ) ^ 2 * l) ≤ 2 * max 1 lamStar ∧
    1 - (innerP lamStar j).eval l ≤ π ^ 2 * (j : ℝ) ^ 2 * l / (2 * lamStar) := by
  set t := arccos (1 - 2 / lamStar * l) with ht
  have hx1 : 2 / lamStar * l ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]; linarith
  have hx0 : 0 < 2 / lamStar * l := by positivity
  have hc : cos t = 1 - 2 / lamStar * l := cos_arccos (by linarith) (by linarith)
  have ht0 : 0 < t := arccos_pos.mpr (by linarith)
  have htπ : t ≤ π := arccos_le_pi _
  have hs0 : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsl : sin (t / 2) ^ 2 = l / lamStar := by
    have := one_sub_cos_eq t; rw [hc] at this; field_simp at this ⊢; linarith
  have hu := innerP_eval_cos lamStar j l t hc
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
  have hf := fejer_mul t hj
  rw [one_sub_cos_eq, one_sub_cos_eq] at hf
  have hF : fejer j t * sin (t / 2) ^ 2 = sin (j * t / 2) ^ 2 := by
    rw [show (j : ℝ) * t / 2 = j * t / 2 from rfl]; linarith
  have hFnn : 0 ≤ fejer j t := by
    by_contra h; have h := not_le.mp h
    have : fejer j t * sin (t / 2) ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith [sq_nonneg (sin (j * t / 2))]
  obtain ⟨hb1, hb2⟩ := fejer_bounds j t
  rw [hu]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hj2]; linarith
  · -- `u (1 + j² λ_* s) ≤ 2`, `s = sin²(t/2)`
    have hFs : fejer j t * sin (t / 2) ^ 2 ≤ 1 := by rw [hF]; nlinarith [sin_sq_le_one (j * t / 2)]
    have hl' : l = lamStar * sin (t / 2) ^ 2 := by rw [hsl]; field_simp
    have hm1 : 1 ≤ max 1 lamStar := le_max_left _ _
    have hm2 : lamStar ≤ max 1 lamStar := le_max_right _ _
    have hu2 : ((j : ℝ) ^ 2)⁻¹ * fejer j t * (1 + (j : ℝ) ^ 2 * sin (t / 2) ^ 2) ≤ 2 := by
      have : ((j : ℝ) ^ 2)⁻¹ * fejer j t ≤ 1 := by rw [inv_mul_le_iff₀ hj2]; linarith
      have e : ((j : ℝ) ^ 2)⁻¹ * fejer j t * (1 + (j : ℝ) ^ 2 * sin (t / 2) ^ 2) =
          ((j : ℝ) ^ 2)⁻¹ * fejer j t + fejer j t * sin (t / 2) ^ 2 := by field_simp
      linarith
    have hu0 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ * fejer j t := by positivity
    have hs2 : 0 ≤ sin (t / 2) ^ 2 := sq_nonneg _
    have h3 : 1 + (j : ℝ) ^ 2 * l ≤ max 1 lamStar * (1 + (j : ℝ) ^ 2 * sin (t / 2) ^ 2) := by
      rw [hl']; nlinarith [mul_le_mul_of_nonneg_right hm2 (mul_nonneg hj2.le hs2)]
    calc ((j : ℝ) ^ 2)⁻¹ * fejer j t * (1 + (j : ℝ) ^ 2 * l)
        ≤ ((j : ℝ) ^ 2)⁻¹ * fejer j t * (max 1 lamStar * (1 + (j : ℝ) ^ 2 * sin (t / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 hu0
      _ = max 1 lamStar * (((j : ℝ) ^ 2)⁻¹ * fejer j t * (1 + (j : ℝ) ^ 2 * sin (t / 2) ^ 2)) := by ring
      _ ≤ max 1 lamStar * 2 := mul_le_mul_of_nonneg_left hu2 (by linarith)
      _ = 2 * max 1 lamStar := by ring
  · -- `1 - u ≤ j² t²/2 ≤ π² j² λ/(2λ_*)`
    have h1 : 1 - ((j : ℝ) ^ 2)⁻¹ * fejer j t ≤ (j : ℝ) ^ 2 * t ^ 2 / 2 := by
      have : 1 - ((j : ℝ) ^ 2)⁻¹ * fejer j t = ((j : ℝ) ^ 2)⁻¹ * ((j : ℝ) ^ 2 - fejer j t) := by
        field_simp
      rw [this, inv_mul_le_iff₀ hj2]; nlinarith
    have hsin := mul_le_sin (x := t / 2) (by linarith) (by linarith)
    have ht2 : t ^ 2 ≤ π ^ 2 * (l / lamStar) := by
      rw [← hsl]
      have : t ≤ π * sin (t / 2) := by
        have := pi_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ this] at hsin; linarith
      calc t ^ 2 ≤ (π * sin (t / 2)) ^ 2 := pow_le_pow_left₀ ht0.le this 2
        _ = π ^ 2 * sin (t / 2) ^ 2 := by ring
    calc 1 - ((j : ℝ) ^ 2)⁻¹ * fejer j t ≤ (j : ℝ) ^ 2 * t ^ 2 / 2 := h1
      _ ≤ (j : ℝ) ^ 2 * (π ^ 2 * (l / lamStar)) / 2 := by gcongr
      _ = π ^ 2 * (j : ℝ) ^ 2 * l / (2 * lamStar) := by field_simp

/-- (e.filterdecay) at `0 < λ ≤ λ_*`. -/
private theorem decay_pos (lamStar : ℝ) (hl : 0 < lamStar) (j : ℕ) (hj : 1 ≤ j) (l : ℝ) (hl0 : 0 < l)
    (hll : l ≤ lamStar) :
    0 ≤ (chiPoly lamStar j).eval l ∧
    (chiPoly lamStar j).eval l ≤ 8 * max 1 lamStar ^ 3 * (1 + (j : ℝ) ^ 2 * l) ^ (-3 : ℤ) ∧
    0 ≤ (psiPoly lamStar j).eval l ∧
    (psiPoly lamStar j).eval l ≤ 3 * π ^ 2 / (2 * lamStar) * (j : ℝ) ^ 2 := by
  obtain ⟨hu0, hu1, hu2, hu3⟩ := inner_bounds lamStar hl j hj l hl0 hll
  set u := (innerP lamStar j).eval l
  have hpos : 0 < 1 + (j : ℝ) ^ 2 * l := by positivity
  have hψ : l * (psiPoly lamStar j).eval l = 1 - u ^ 3 := by
    have := congrArg (eval l) (X_mul_psiPoly lamStar hj)
    rwa [eval_mul, eval_X, eval_sub, eval_one, chiPoly_eq, eval_pow] at this
  rw [chiPoly_eq, eval_pow]
  have hu3' : 0 ≤ 1 - u ^ 3 := by
    have : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    linarith
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc u ^ 3 * (1 + (j : ℝ) ^ 2 * l) ^ 3 = (u * (1 + (j : ℝ) ^ 2 * l)) ^ 3 := by ring
      _ ≤ (2 * max 1 lamStar) ^ 3 := pow_le_pow_left₀ (by positivity) hu2 3
      _ = 8 * max 1 lamStar ^ 3 := by ring
  · have : 0 ≤ l * (psiPoly lamStar j).eval l := by rw [hψ]; exact hu3'
    exact (mul_nonneg_iff_of_pos_left hl0).mp this
  · have h3 : 1 - u ^ 3 ≤ 3 * (1 - u) := by
      have : 0 ≤ (1 - u) * (2 - u - u ^ 2) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    have : l * (psiPoly lamStar j).eval l ≤ l * (3 * π ^ 2 / (2 * lamStar) * (j : ℝ) ^ 2) := by
      rw [hψ]
      calc 1 - u ^ 3 ≤ 3 * (1 - u) := h3
        _ ≤ 3 * (π ^ 2 * (j : ℝ) ^ 2 * l / (2 * lamStar)) := by linarith
        _ = l * (3 * π ^ 2 / (2 * lamStar) * (j : ℝ) ^ 2) := by field_simp
    exact le_of_mul_le_mul_left this hl0

/-- The bound of `ψ_j` also at `λ = 0`, by continuity. -/
private theorem psi_zero (lamStar : ℝ) (hl : 0 < lamStar) (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ (psiPoly lamStar j).eval 0 ∧
    (psiPoly lamStar j).eval 0 ≤ 3 * π ^ 2 / (2 * lamStar) * (j : ℝ) ^ 2 := by
  have hc : Filter.Tendsto (fun l => (psiPoly lamStar j).eval l) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((psiPoly lamStar j).eval 0)) :=
    ((psiPoly lamStar j).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ l in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < l ∧ l ≤ lamStar := by
    have h1 : ∀ᶠ l in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < l := self_mem_nhdsWithin
    have h2 : ∀ᶠ l in nhdsWithin (0 : ℝ) (Set.Ioi 0), l < lamStar :=
      nhdsWithin_le_nhds (Iio_mem_nhds hl)
    exact (h1.and h2).mono fun l h => ⟨h.1, h.2.le⟩
  constructor
  · exact ge_of_tendsto hc (hev.mono fun l h => (decay_pos lamStar hl j hj l h.1 h.2).2.2.1)
  · exact le_of_tendsto hc (hev.mono fun l h => (decay_pos lamStar hl j hj l h.1 h.2).2.2.2)

/-- The polynomial claims of x.filters for every `λ_* > 0`. -/
theorem polyClaims_of_pos (lamStar : ℝ) (hl : 0 < lamStar) :
    ∃ C : ℝ, 1 ≤ C ∧ M456.Filters.PolyClaims lamStar C := by
  set C₁ := 28 * (3 + 2 * |2 / lamStar|) ^ 3
  set C₂ := 8 * max 1 lamStar ^ 3
  set C₃ := 3 * π ^ 2 / (2 * lamStar)
  have hC₁ : 1 ≤ C₁ := by
    have : 1 ≤ (3 + 2 * |2 / lamStar|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg (2 / lamStar)])
    linarith
  refine ⟨max C₁ (max C₂ C₃), hC₁.trans (le_max_left _ _), fun j hj => ?_⟩
  have hj1 : 1 ≤ j := by omega
  have hC1j : C₁ ^ j ≤ max C₁ (max C₂ C₃) ^ j := pow_le_pow_left₀ (by linarith) (le_max_left _ _) j
  obtain ⟨hl1, hl2⟩ := chiPoly_l1 lamStar hj1
  refine ⟨chiPoly_eval_zero lamStar hj1, fun t ht0 htπ => chiPoly_eval_sin lamStar hl.ne' j hj1 t ht0 htπ,
    X_mul_psiPoly lamStar hj1, chiPoly_natDegree lamStar j, psiPoly_natDegree lamStar j,
    hl1.trans hC1j, hl2.trans hC1j, fun l hl0 hll => ?_⟩
  have hC2 : C₂ ≤ max C₁ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : C₃ ≤ max C₁ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
  have hj2 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := by positivity
  rcases hl0.eq_or_lt with rfl | hl0
  · rw [chiPoly_eval_zero lamStar hj1]
    obtain ⟨h1, h2⟩ := psi_zero lamStar hl j hj1
    have hC2' : 1 ≤ C₂ := by
      have : 1 ≤ max 1 lamStar ^ 3 := one_le_pow₀ (le_max_left _ _)
      linarith
    refine ⟨zero_le_one, ?_, h1, h2.trans (mul_le_mul_of_nonneg_right hC3 hj2)⟩
    simp only [mul_zero, add_zero, one_zpow, mul_one]
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := decay_pos lamStar hl j hj1 l hl0 hll
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hC2 (by positivity)), h3,
      h4.trans (mul_le_mul_of_nonneg_right hC3 hj2)⟩

end YMFlow.M456.Proofs.Filters
