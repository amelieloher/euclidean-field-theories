module

public import Phi44.Proofs.S1011.Qdiff.Norm
public import Phi44.Defs.S8a.StepObjects
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two tensor differences in lines 3652 and 3660–3666. -/

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {ρ : ℝ}

private theorem qdiff_norm_add_bound {F G : (Fin 4 → TorusSite N) → ℝ} {a b : ℝ}
    (hF : norm4 ρ F ≤ a) (hG : norm4 ρ G ≤ b) :
    norm4 ρ (fun xs => F xs + G xs) ≤ a + b :=
  qdiff_norm_triangle.trans (add_le_add hF hG)

public theorem qdiff_norm_sub_bound {F G : (Fin 4 → TorusSite N) → ℝ} {a b : ℝ}
    (hF : norm4 ρ F ≤ a) (hG : norm4 ρ G ≤ b) :
    norm4 ρ (fun xs => F xs - G xs) ≤ a + b := by
  simpa only [sub_eq_add_neg] using qdiff_norm_add_bound hF (qdiff_norm_neg.trans hG)

public theorem qdiff_norm_mul_bound {F : (Fin 4 → TorusSite N) → ℝ} {a A B : ℝ}
    (ha : |a| ≤ A) (_hB : 0 ≤ B) (hF : norm4 ρ F ≤ B) :
    norm4 ρ (fun xs => a * F xs) ≤ A * B :=
  (qdiff_norm_mul a).trans (mul_le_mul ha hF qdiff_norm_nonneg ((abs_nonneg _).trans ha))

/-- The arithmetic of the profile difference (paper line 3652). -/
public theorem qdiff_profile_difference {P P₀ P₁ P' : (Fin 4 → TorusSite N) → ℝ}
    {a b A B E₀ E₁ E₂ : ℝ}
    (ha : |a - b| ≤ A) (hb : |b| ≤ B)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (h₀ : norm4 ρ (fun xs => P xs - P₀ xs) ≤ E₀)
    (h₁ : norm4 ρ (fun xs => P xs - P₁ xs) ≤ E₁)
    (h₂ : norm4 ρ (fun xs => P₁ xs - P' xs) ≤ E₂) :
    norm4 ρ (fun xs => a * P xs - b * P' xs - (a - b) * P₀ xs) ≤
      A * E₀ + B * (E₁ + E₂) := by
  have he : (fun xs => a * P xs - b * P' xs - (a - b) * P₀ xs) =
      fun xs => (a - b) * (P xs - P₀ xs) + b * ((P xs - P₁ xs) + (P₁ xs - P' xs)) := by
    funext xs
    ring
  rw [he]
  exact qdiff_norm_add_bound (qdiff_norm_mul_bound ha hE₀ h₀)
    (qdiff_norm_mul_bound hb (add_nonneg hE₁ hE₂) (qdiff_norm_add_bound h₁ h₂))

/-- Removing the total of a tensor uses the reference profile. -/
@[expose] public noncomputable def qdiffNormalize
    (F P : (Fin 4 → TorusSite N) → ℝ) (xs : Fin 4 → TorusSite N) : ℝ :=
  F xs - (tensorTotal F / tensorTotal P) * P xs

private theorem qdiff_total_sub {F G : (Fin 4 → TorusSite N) → ℝ} :
    tensorTotal (fun xs => F xs - G xs) = tensorTotal F - tensorTotal G := by
  simp only [tensorTotal, Finset.sum_sub_distrib]

/-- Comparison of the subtracted multiples of the profiles. The lower
bound on the two profile totals controls the denominators. -/
public theorem qdiff_normalize_difference (hρ : 0 ≤ ρ)
    {F G P Q : (Fin 4 → TorusSite N) → ℝ} {E U V X : ℝ}
    (hE : 0 ≤ E) (hU : 0 ≤ U) (hV : 0 ≤ V) (hX : 0 ≤ X)
    (hF : norm4 ρ G ≤ U) (hQ : norm4 ρ Q ≤ V)
    (hP : (1 / 81 : ℝ) ≤ tensorTotal P) (hQ₀ : (1 / 81 : ℝ) ≤ tensorTotal Q)
    (hFG : norm4 ρ (fun xs => F xs - G xs) ≤ E)
    (hPQ : norm4 ρ (fun xs => P xs - Q xs) ≤ X) :
    norm4 ρ (fun xs => qdiffNormalize F P xs - qdiffNormalize G Q xs) ≤
      E + (81 * (U + E)) * X + (81 * E + 81 ^ 2 * U * X) * V := by
  have hft : |tensorTotal F - tensorTotal G| ≤ E := by
    rw [← qdiff_total_sub]
    exact (qdiff_total_le_norm hρ).trans hFG
  have hpt : |tensorTotal P - tensorTotal Q| ≤ X := by
    rw [← qdiff_total_sub]
    exact (qdiff_total_le_norm hρ).trans hPQ
  have hgt : |tensorTotal G| ≤ U := (qdiff_total_le_norm hρ).trans hF
  have hft' : |tensorTotal F| ≤ U + E := by
    rw [show tensorTotal F = tensorTotal G + (tensorTotal F - tensorTotal G) by ring]
    exact (abs_add_le ..).trans (add_le_add hgt hft)
  have hp : 0 < tensorTotal P := (by norm_num : (0 : ℝ) < 1 / 81).trans_le hP
  have hq : 0 < tensorTotal Q := (by norm_num : (0 : ℝ) < 1 / 81).trans_le hQ₀
  have hpinv : (tensorTotal P)⁻¹ ≤ 81 := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hqinv : (tensorTotal Q)⁻¹ ≤ 81 := by
    rw [← one_div]
    apply (div_le_iff₀ hq).mpr
    linarith
  have hcoef₀ : |tensorTotal F / tensorTotal P| ≤ 81 * (U + E) := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le), mul_comm 81]
    exact mul_le_mul hft' hpinv (inv_nonneg.mpr hp.le) (add_nonneg hU hE)
  have hcoef₁ : |tensorTotal F / tensorTotal P - tensorTotal G / tensorTotal Q| ≤
      81 * E + 81 ^ 2 * U * X := by
    rw [show tensorTotal F / tensorTotal P - tensorTotal G / tensorTotal Q =
      (tensorTotal F - tensorTotal G) * (tensorTotal P)⁻¹ +
        tensorTotal G * (tensorTotal Q - tensorTotal P) * ((tensorTotal P)⁻¹ * (tensorTotal Q)⁻¹) by
      field_simp [hp.ne', hq.ne']; ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le), mul_comm 81]
      exact mul_le_mul hft hpinv (inv_nonneg.mpr hp.le) hE
    · simp only [abs_mul, abs_sub_comm (tensorTotal Q) (tensorTotal P),
        abs_of_nonneg (inv_nonneg.mpr hp.le), abs_of_nonneg (inv_nonneg.mpr hq.le)]
      exact (mul_le_mul (mul_le_mul hgt hpt (abs_nonneg _) hU)
        (mul_le_mul hpinv hqinv (inv_nonneg.mpr hq.le) (by norm_num))
        (mul_nonneg (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le)) (mul_nonneg hU hX)).trans_eq (by ring)
  have he : (fun xs => qdiffNormalize F P xs - qdiffNormalize G Q xs) =
      fun xs => ((F xs - G xs) - (tensorTotal F / tensorTotal P) * (P xs - Q xs)) -
        (tensorTotal F / tensorTotal P - tensorTotal G / tensorTotal Q) * Q xs := by
    funext xs
    simp only [qdiffNormalize]
    ring
  rw [he]
  exact qdiff_norm_sub_bound
    (qdiff_norm_sub_bound hFG (qdiff_norm_mul_bound hcoef₀ hX hPQ))
    (qdiff_norm_mul_bound hcoef₁ hV hQ)

end Phi44.Proofs
