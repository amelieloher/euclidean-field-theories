module

public import Phi44.Proofs.S7b.Split.Products
import Mathlib.Probability.Moments.Covariance

/-!
# Covariance across the separating set

The exponential multiplier from line 1349 supplies the spatial decay, and
the local product gradient estimates supply the size of each block.
-/

open Finset MeasureTheory ProbabilityTheory Real

namespace Phi44.Proofs.Split

private theorem sqNormFourThirds_le {M : ℕ} [NeZero M] (g : TorusField M) :
    sqNormFourThirds g ≤ (∑ v, |g v|) ^ 2 := by
  let T := ∑ v, |g v|
  have hT : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
  have h : ∑ v, |g v| ^ (4 / 3 : ℝ) ≤ T ^ (4 / 3 : ℝ) := calc
    _ ≤ ∑ v, |g v| * T ^ (1 / 3 : ℝ) := by
      refine sum_le_sum fun v _ => ?_
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
        rpow_add_of_nonneg (abs_nonneg _) zero_le_one (by norm_num), rpow_one]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _)
        (single_le_sum (f := fun u => |g u|) (fun _ _ => abs_nonneg _) (mem_univ v)) (by norm_num))
        (abs_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      change T * T ^ (1 / 3 : ℝ) = _
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
        rpow_add_of_nonneg hT zero_le_one (by norm_num), rpow_one]
  unfold sqNormFourThirds
  refine (rpow_le_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) h (by norm_num)).trans_eq ?_
  rw [← rpow_mul hT, show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num, rpow_two]

private theorem gradient_moment_bound {M l : ℕ} [NeZero M]
    {μ : Measure (TorusField M)} {rs N R : ℝ} (_hR : 0 ≤ R)
    {x : Fin l → TorusSite M} {s : Fin l → ℝ} {f : Fin l → TorusField M → ℝ}
    (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (Q : Finset (Fin l)) (ρ : TorusField M) {a : ℝ} (ha : 0 ≤ a)
    (hρ₀ : ∀ v, 0 ≤ ρ v) (hρ : ∀ i ∈ Q, ∀ v, ρ v ≤ a * exp (rs * torusDist v (x i)))
    (hInt : Integrable (fun φ => (∑ i, localGrowth rs N (x i) φ) ^ (2 * Q.card)) μ)
    (hMom : ∫ φ, (∑ i, localGrowth rs N (x i) φ) ^ (2 * Q.card) ∂μ ≤ 2 * R ^ (2 * Q.card))
    (hI : Integrable (fun φ => sqNormFourThirds
      (fun v => ρ v * sitePartial v (fun η => ∏ i ∈ Q, f i η) φ)) μ) :
    ∫ φ, sqNormFourThirds (fun v => ρ v * sitePartial v (fun η => ∏ i ∈ Q, f i η) φ) ∂μ ≤
      2 * ((l : ℝ) * a * (∏ i ∈ Q, s i) * R ^ Q.card) ^ 2 := by
  let K := (l : ℝ) * a * ∏ i ∈ Q, s i
  let G (φ : TorusField M) := ∑ i, localGrowth rs N (x i) φ
  have hS : 0 ≤ ∏ i ∈ Q, s i := prod_nonneg fun i _ => local_size_nonneg hf i
  have hcard : (Q.card : ℝ) ≤ l := by
    exact_mod_cast (Q.card_le_univ.trans_eq (Fintype.card_fin l))
  calc
    _ ≤ ∫ φ, K ^ 2 * G φ ^ (2 * Q.card) ∂μ := by
      refine integral_mono hI (hInt.const_mul _) fun φ => ?_
      have hG : 0 ≤ G φ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
      refine (sqNormFourThirds_le _).trans ?_
      have hh := (weighted_product_gradient hf Q φ ρ hρ₀ ha hρ).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard ha) hS) (pow_nonneg hG _))
      refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hh 2).trans_eq ?_
      rw [mul_pow, pow_mul' (G φ)]
    _ = K ^ 2 * ∫ φ, G φ ^ (2 * Q.card) ∂μ := integral_const_mul _ _
    _ ≤ K ^ 2 * (2 * R ^ (2 * Q.card)) := mul_le_mul_of_nonneg_left hMom (sq_nonneg _)
    _ = _ := by rw [pow_mul' R, mul_pow]; ring

private theorem split_multiplier {b M l : ℕ} [NeZero b] [NeZero M]
    {c ζ rs r d : ℝ} (hζ : 0 ≤ ζ) (hr : 0 ≤ r) (hrc : r ≤ c / b) (hrr : r ≤ rs)
    (x : Fin l → TorusSite M) (S : Finset (Fin l)) (hS : S.Nonempty)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, d ≤ torusDist (x i) (x j)) :
    ∃ ρ : TorusField M, IsMultiplier b c ζ ρ ∧ (∀ v, 0 < ρ v) ∧
      (∀ i ∈ S, ∀ v, ρ v ≤ exp (rs * torusDist v (x i))) ∧
      ∀ j ∉ S, ∀ v, (ρ v)⁻¹ ≤ exp (-r * d) * exp (rs * torusDist v (x j)) := by
  classical
  let A (v : TorusSite M) := S.image fun i => torusDist v (x i)
  let m (v : TorusSite M) := (A v).min' (hS.image _)
  have hmin (v : TorusSite M) (i : Fin l) (hi : i ∈ S) : m v ≤ torusDist v (x i) :=
    min'_le (A v) _ (mem_image_of_mem _ hi)
  have hattain (v : TorusSite M) : ∃ i ∈ S, torusDist v (x i) = m v :=
    mem_image.mp (min'_mem (A v) (hS.image _))
  have hdiff (u v : TorusSite M) : m u - m v ≤ torusDist u v := by
    obtain ⟨i, hi, he⟩ := hattain v
    have hh := (hmin u i hi).trans (dist_triangle u v (x i))
    rw [he] at hh
    linarith only [hh]
  let ρ (v : TorusSite M) := exp (r * m v)
  refine ⟨ρ, ⟨fun v => r * m v, 0, 0, ?_, le_rfl, hζ, ?_⟩, fun _ => exp_pos _, ?_, ?_⟩
  · intro u v
    rw [← mul_sub, abs_mul, abs_of_nonneg hr]
    have hL : |m u - m v| ≤ torusDist u v := by
      have hh := hdiff v u
      rw [dist_symm v u] at hh
      exact abs_le.mpr ⟨by linarith only [hh], hdiff u v⟩
    exact (mul_le_mul_of_nonneg_left hL hr).trans (by
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hrc (dist_nonneg _ _))
  · intro v
    change ρ v = ρ v * _ ^ (0 : ℝ)
    rw [rpow_zero, mul_one]
  · intro i hi v
    exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hmin v i hi) hr).trans
      (mul_le_mul_of_nonneg_right hrr (dist_nonneg _ _)))
  · intro j hj v
    obtain ⟨i, hi, he⟩ := hattain v
    have hh := (hsep i hi j hj).trans (dist_triangle (x i) v (x j))
    rw [dist_symm (x i) v, he] at hh
    change (exp (r * m v))⁻¹ ≤ _
    rw [← exp_neg, ← exp_add, exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_left hh hr
    have h₂ := mul_le_mul_of_nonneg_right hrr (dist_nonneg v (x j))
    nlinarith only [h₁, h₂]

/-- Covariance error in a single moment after replacing it by its two
separated moments. The two sets together use each index of the block once. -/
public theorem split_moment_error {b M l : ℕ} [NeZero b] [NeZero M]
    {μ : Measure (TorusField M)} [IsProbabilityMeasure μ]
    {c ζ rs N r d C R : ℝ} (hζ : 0 ≤ ζ) (hr : 0 ≤ r) (hrc : r ≤ c / b) (hrr : r ≤ rs)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    {x : Fin l → TorusSite M} {s : Fin l → ℝ} {f : Fin l → TorusField M → ℝ}
    (hf : ∀ i, IsLocalFunction rs N (x i) (s i) (f i))
    (hgrad : ∀ Q : Finset (Fin l), HasExpGradient (fun φ => ∏ i ∈ Q, f i φ))
    (hInt : ∀ k : ℕ, Integrable (fun φ => (∑ i, localGrowth rs N (x i) φ) ^ k) μ)
    (hMom : ∀ k : ℕ, k ≤ 2 * l →
      ∫ φ, (∑ i, localGrowth rs N (x i) φ) ^ k ∂μ ≤ 2 * R ^ k)
    (hcov : ∀ ρ : TorusField M, IsMultiplier b c ζ ρ → ∀ F₁ F₂ : TorusField M → ℝ,
      HasExpGradient F₁ → HasExpGradient F₂ → MemLp F₁ 2 μ ∧ MemLp F₂ 2 μ ∧
      Integrable (fun φ => sqNormFourThirds fun v => ρ v * sitePartial v F₁ φ) μ ∧
      Integrable (fun φ => sqNormFourThirds fun v => (ρ v)⁻¹ * sitePartial v F₂ φ) μ ∧
      covariance F₁ F₂ μ ^ 2 ≤
        C * (∫ φ, sqNormFourThirds (fun v => ρ v * sitePartial v F₁ φ) ∂μ) *
          ∫ φ, sqNormFourThirds (fun v => (ρ v)⁻¹ * sitePartial v F₂ φ) ∂μ)
    (S : Finset (Fin l)) (hS : S.Nonempty)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, d ≤ torusDist (x i) (x j))
    (Q : Finset (Fin l)) :
    let m (A : Finset (Fin l)) := ∫ φ, ∏ i ∈ A, f i φ ∂μ
    |m Q - m (Q ∩ S) * m (Q \ S)| ≤
      (2 * (l : ℝ) ^ 2 * (C + 1)) * exp (-r * d) * ∏ i ∈ Q, s i * R := by
  classical
  dsimp only
  let A := Q ∩ S
  let B := Q \ S
  let F₁ (φ : TorusField M) := ∏ i ∈ A, f i φ
  let F₂ (φ : TorusField M) := ∏ i ∈ B, f i φ
  let e := exp (-r * d)
  obtain ⟨ρ, hρ, hρ₀, hρA, hρB⟩ := split_multiplier (b := b) hζ hr hrc hrr x S hS hsep
  obtain ⟨hF₁, hF₂, hI₁, hI₂, hSq⟩ := hcov ρ hρ F₁ F₂ (hgrad A) (hgrad B)
  have hA (i) (hi : i ∈ A) := (mem_inter.mp hi).2
  have hB (i) (hi : i ∈ B) := (mem_sdiff.mp hi).2
  have hk (D : Finset (Fin l)) : 2 * D.card ≤ 2 * l := by
    exact Nat.mul_le_mul_left _ (D.card_le_univ.trans_eq (Fintype.card_fin l))
  let I₁ := ∫ φ, sqNormFourThirds (fun v => ρ v * sitePartial v F₁ φ) ∂μ
  let I₂ := ∫ φ, sqNormFourThirds (fun v => (ρ v)⁻¹ * sitePartial v F₂ φ) ∂μ
  let P (D : Finset (Fin l)) := ∏ i ∈ D, s i * R
  have hP (D) : 0 ≤ P D := prod_nonneg fun i _ => mul_nonneg (local_size_nonneg hf i) hR
  have hP' (D) : (∏ i ∈ D, s i) * R ^ D.card = P D := by
    rw [← prod_const, ← prod_mul_distrib]
  have hBound₁ : I₁ ≤ 2 * ((l : ℝ) * P A) ^ 2 := by
    have hh := gradient_moment_bound hR hf A ρ zero_le_one (fun v => (hρ₀ v).le)
      (fun i hi v => by simpa only [one_mul] using hρA i (hA i hi) v)
      (hInt _) (hMom _ (hk A)) hI₁
    simpa only [mul_one, mul_assoc, hP'] using hh
  have hBound₂ : I₂ ≤ 2 * ((l : ℝ) * e * P B) ^ 2 := by
    have hh := gradient_moment_bound hR hf B (fun v => (ρ v)⁻¹) (exp_pos _).le
      (fun v => inv_nonneg.mpr (hρ₀ v).le) (fun j hj => hρB j (hB j hj))
      (hInt _) (hMom _ (hk B)) hI₂
    simpa only [mul_assoc, hP'] using hh
  have hI₂₀ : 0 ≤ I₂ := integral_nonneg fun _ => rpow_nonneg
    (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) _
  have hdis : Disjoint A B := by
    exact disjoint_left.mpr fun i hiA hiB => hB i hiB (hA i hiA)
  have hun : A ∪ B = Q := by
    ext i
    simp [A, B]
    tauto
  have hPP : P A * P B = P Q := by
    dsimp [P]
    rw [← prod_union hdis, hun]
  have hn : 0 ≤ 2 * (l : ℝ) ^ 2 * (C + 1) * e * P Q := by positivity [hP Q, exp_pos (-r * d)]
  have hsquare : |covariance F₁ F₂ μ| ^ 2 ≤ (2 * (l : ℝ) ^ 2 * (C + 1) * e * P Q) ^ 2 := by
    rw [sq_abs]
    calc
      _ ≤ C * I₁ * I₂ := hSq
      _ ≤ C * (2 * ((l : ℝ) * P A) ^ 2) * (2 * ((l : ℝ) * e * P B) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBound₁ hC) hBound₂ hI₂₀ (by positivity)
      _ = C * (2 * (l : ℝ) ^ 2 * e * P Q) ^ 2 := by rw [← hPP]; ring
      _ ≤ (2 * (l : ℝ) ^ 2 * (C + 1) * e * P Q) ^ 2 := by
        have hCC : C ≤ (C + 1) ^ 2 := by nlinarith only [hC, sq_nonneg C]
        convert mul_le_mul_of_nonneg_right hCC (sq_nonneg (2 * (l : ℝ) ^ 2 * e * P Q)) using 1
        ring
  have hcov' := (sq_le_sq₀ (abs_nonneg _) hn).mp hsquare
  have heq : F₁ * F₂ = fun φ => ∏ i ∈ Q, f i φ := by
    funext φ
    change (∏ i ∈ A, f i φ) * (∏ i ∈ B, f i φ) = _
    rw [← prod_union hdis, hun]
  rw [covariance_eq_sub hF₁ hF₂, heq] at hcov'
  exact hcov'

end Phi44.Proofs.Split
