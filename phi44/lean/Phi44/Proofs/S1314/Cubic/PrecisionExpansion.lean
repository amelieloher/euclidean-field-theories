module

public import Phi44.Proofs.S1314.Cubic.AliasRemainder
public import Phi44.Proofs.S1314.Cubic.ReferenceDispersion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small-momentum precision of the reference measure

The central scaled dispersion supplies the quadratic term. Clearing
the central alias makes the estimate uniform in the fine block width
and allows the mass to enter additively, as in line 4855.
-/

open Matrix Finset Complex
open scoped Matrix

namespace Phi44.Proofs

private theorem product_sub_one {ι : Type} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 2) :
    ‖∏ i ∈ s, f i‖ ≤ (2 : ℝ) ^ s.card ∧
    ‖(∏ i ∈ s, f i) - 1‖ ≤ (2 : ℝ) ^ s.card * ∑ i ∈ s, ‖f i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    obtain ⟨hn, he⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hx₂ := hf x (mem_insert_self _ _)
    rw [prod_insert hx, sum_insert hx, card_insert_of_notMem hx, pow_succ']
    refine ⟨by rw [norm_mul]; exact mul_le_mul hx₂ hn (norm_nonneg _) (by norm_num), ?_⟩
    rw [show f x * (∏ i ∈ s, f i) - 1 = (f x - 1) * (∏ i ∈ s, f i) + ((∏ i ∈ s, f i) - 1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) he).trans ?_
    nlinarith only [mul_nonneg (pow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) s.card)
      (add_nonneg (norm_nonneg (f x - 1)) (sum_nonneg (s := s) fun i _ => norm_nonneg (f i - 1)))]

private theorem centered_alias_zero (s : ℕ) {x : Fin 4 → ℝ} (j : Fin 4) :
    complexAliasMomentum s (fun j => (x j : ℂ)) 0 j = ((x j / (s : ℝ) : ℝ) : ℂ) := by
  simp only [complexAliasMomentum, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero, ofReal_div, ofReal_natCast]

private theorem central_weight_bounds {s : ℕ} [NeZero s] (ho : Odd s) (x : Fin 4 → ℝ)
    (hx : ∀ j, |x j| ≤ 1) :
    let F := complexAliasWeight s (fun j => (x j : ℂ)) 0
    let W := ∑ j, (x j) ^ 2
    ‖F‖ ≤ 16 ∧ ‖F - 1‖ ≤ 16 * W := by
  intro F W
  let f (j : Fin 4) := complexAliasFactor s (complexAliasMomentum s (fun j => (x j : ℂ)) 0 j)
  have he (j : Fin 4) : ‖f j - 1‖ ≤ x j ^ 2 := by
    change ‖complexAliasFactor s (complexAliasMomentum s (fun j => (x j : ℂ)) 0 j) - 1‖ ≤ _
    rw [centered_alias_zero, complexAliasFactor_ofReal s ho, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact cubic_central_aliasFactor (hx j)
  have hf (j : Fin 4) : ‖f j‖ ≤ 2 := by
    have hh := (norm_le_norm_sub_add (f j) 1).trans (add_le_add (he j) (le_of_eq norm_one))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
    rw [sq_abs, one_pow] at hsq
    linarith only [hh, hsq]
  obtain ⟨h₁, h₂⟩ := product_sub_one (univ : Finset (Fin 4)) f (fun j _ => hf j)
  change ‖∏ j, f j‖ ≤ 16 ∧ ‖(∏ j, f j) - 1‖ ≤ 16 * W
  norm_num only [card_univ, Fintype.card_fin, show (2 : ℝ) ^ 4 = 16 by norm_num] at h₁ h₂
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => he j) (by norm_num))⟩

/-- On the centered momentum chart the precision equals the
quadratic continuum dispersion with absolute fourth-order error
and an error proportional to the positive mass. -/
public theorem cubic_periodic_precision_expansion :
    ∃ B > (0 : ℝ), ∀ (s : ℕ) [NeZero s], Odd s → ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x : Fin 4 → ℝ), (∀ j, |x j| ≤ 1) →
      let W := ∑ j, (x j) ^ 2
      ‖periodicRefPrecision s (τ : ℂ) (ν : ℂ) (t : ℂ) (fun j => (x j : ℂ)) - (ν * W : ℝ)‖ ≤
        B * (W ^ 2 + t) := by
  obtain ⟨A, hA, halias⟩ := cubic_noncentral_alias_bound
  obtain ⟨ρ, hρpos, _, hclear⟩ := clearedReferenceDenom_uniform_re_ge
  have hρ₀ : 0 ≤ ρ := hρpos.le
  let B := (1024 : ℝ) * (2500 + 20 * A)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro s _ ho τ hτ ν hν t ht x hx W
  let q (j : Fin 4) := (x j : ℂ)
  let Z := complexAliasDenominator s ν t q 0
  let O : ℝ := ∑ j, 4 * ((s : ℝ) * Real.sin (x j / (2 * s))) ^ 2
  let F := complexAliasWeight s q 0
  let b₀ := complexAliasSmoothing s q 0
  let D := clearedReferenceDenom s τ ν t q
  let L := ∑ k ∈ (centredBlock s).erase 0, complexAliasSmoothing s q k *
    complexAliasWeight s q k ^ 2 / complexAliasDenominator s ν t q k
  have hxπ (j : Fin 4) : |x j| ≤ Real.pi := (hx j).trans (by linarith only [Real.pi_gt_three])
  obtain ⟨hne, hL⟩ := halias s ho ν t hν ht x hxπ
  have hDr : 1 / 1024 ≤ D.re :=
    hclear s ho τ hτ x hxπ q (fun j => by simpa [q] using hρ₀) ν t hν ht ν t
      (by simpa using hρ₀) (by simpa using hρ₀)
  have hD₀ : (1 / 1024 : ℝ) ≤ ‖D‖ := hDr.trans (re_le_norm _)
  have hDne : D ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 1024).trans_le hD₀)
  have hO : complexScaledOmega s q 0 = (O : ℂ) := (cubic_central_scaled_dispersion (s := s) x).1
  obtain ⟨hO₀, hOW, hOerr⟩ := (cubic_central_scaled_dispersion (s := s) x).2
  obtain ⟨hF, hF₁⟩ := central_weight_bounds (s := s) ho x hx
  have hW : 0 ≤ W := hO₀.trans hOW
  have hW₄ : W ≤ 4 := by
    change ∑ j, (x j) ^ 2 ≤ 4
    calc
      _ ≤ ∑ _ : Fin 4, (1 : ℝ) := sum_le_sum fun j _ => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
        rwa [sq_abs, one_pow] at h
      _ = _ := by norm_num
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hdiv (a : ℝ) (ha : 0 ≤ a) : a / (64 * (s : ℝ) ^ 2) ≤ a / 64 :=
    div_le_div_of_nonneg_left ha (by norm_num) (by nlinarith only [hs₁, sq_nonneg ((s : ℝ) - 1)])
  have hZ : Z = ((ν * O + (t - t * (O / (64 * (s : ℝ) ^ 2))) : ℝ) : ℂ) := by
    simp only [Z, complexAliasDenominator, hO]
    push_cast
    ring
  have hmass : 0 ≤ t - t * (O / (64 * (s : ℝ) ^ 2)) ∧ t - t * (O / (64 * (s : ℝ) ^ 2)) ≤ t := by
    have h := (hdiv O hO₀).trans (show O / 64 ≤ 1 by linarith only [hW₄, hOW])
    exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right ht.1 h),
      sub_le_self _ (mul_nonneg ht.1 (by positivity))⟩
  have hZsize : ‖Z‖ ≤ 2 * W + t := by
    rw [hZ, norm_real, Real.norm_of_nonneg (add_nonneg (mul_nonneg hν₀ hO₀) hmass.1)]
    exact add_le_add (mul_le_mul hν.2 hOW hO₀ (by norm_num)) hmass.2
  have hZerr : ‖Z - (ν * W : ℝ)‖ ≤ W ^ 2 / 6 + t := by
    rw [hZ, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [show ν * O + (t - t * (O / (64 * (s : ℝ) ^ 2))) - ν * W =
      ν * (O - W) + (t - t * (O / (64 * (s : ℝ) ^ 2))) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hν₀]
      linarith only [mul_le_mul hν.2 hOerr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [abs_of_nonneg hmass.1]
      exact hmass.2
  have hb₀ : ‖b₀ - 1‖ ≤ W := by
    simp only [b₀, complexAliasSmoothing, hO, sub_sub_cancel_left, norm_neg, norm_div, norm_mul,
      Complex.norm_ofNat, norm_pow, Complex.norm_natCast, norm_real]
    rw [Real.norm_of_nonneg hO₀]
    exact (hdiv O hO₀).trans (by linarith only [hOW, hW])
  have hF₂ : ‖F ^ 2 - 1‖ ≤ 272 * W := by
    rw [show F ^ 2 - 1 = (F - 1) * (F + 1) by ring, norm_mul]
    have hh : ‖F + 1‖ ≤ 17 := (norm_add_le ..).trans (by
      rw [norm_one]
      linarith only [hF])
    have hF₁' : ‖F - 1‖ ≤ 16 * W := hF₁
    exact (mul_le_mul hF₁' hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hbF : ‖b₀ * F ^ 2 - 1‖ ≤ 528 * W := by
    rw [show b₀ * F ^ 2 - 1 = (b₀ - 1) * F ^ 2 + (F ^ 2 - 1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_pow]
    have h := mul_le_mul hb₀ (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg _) hW
    linarith only [h, hF₂]
  have hDrepr : D - 1 = (τ : ℂ) * Z + (b₀ * F ^ 2 - 1) + Z * L := by
    unfold D clearedReferenceDenom
    have h (k : Site) : complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 *
        complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k =
      Z * (complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 / complexAliasDenominator s ν t q k) := by
      dsimp [Z]
      rw [mul_div_assoc]
      ring
    simp only [h, ← mul_sum, L, b₀, F, Z]
    ring
  have hDerr : ‖D - 1‖ ≤ (532 + 2 * A) * W + (2 + A) * t := by
    rw [hDrepr]
    have hh : ‖(τ : ℂ) * Z‖ ≤ 2 * (2 * W + t) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hτ.1]
      exact mul_le_mul hτ.2 hZsize (norm_nonneg _) (by norm_num)
    have hZZ : ‖Z * L‖ ≤ (2 * W + t) * A := by
      rw [norm_mul]
      exact mul_le_mul hZsize hL (norm_nonneg _) (add_nonneg (mul_nonneg (by norm_num) hW) ht.1)
    have h := (norm_add_le ((τ : ℂ) * Z + (b₀ * F ^ 2 - 1)) (Z * L)).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add hh hbF)) hZZ)
    linarith only [h]
  rw [periodicRefPrecision_eq_cleared ho τ ν t q hne hDne]
  change ‖Z / D - (ν * W : ℝ)‖ ≤ B * (W ^ 2 + t)
  let X : ℂ := (ν * W : ℝ)
  have hX : ‖X‖ ≤ 2 * W := by
    dsimp only [X]
    rw [norm_real, Real.norm_of_nonneg (mul_nonneg hν₀ hW)]
    exact mul_le_mul_of_nonneg_right hν.2 hW
  change ‖Z / D - X‖ ≤ _
  rw [show Z / D - X = ((Z - X) - X * (D - 1)) / D by field_simp [hDne]; ring, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hDne)).mpr
  have hz : ‖Z - X‖ ≤ W ^ 2 / 6 + t := hZerr
  have hh : ‖X * (D - 1)‖ ≤ (2 * W) * ((532 + 2 * A) * W + (2 + A) * t) := by
    rw [norm_mul]
    exact mul_le_mul hX hDerr (norm_nonneg _) (mul_nonneg (by norm_num) hW)
  refine (norm_sub_le _ _).trans ((add_le_add hz hh).trans ?_)
  have hD := mul_le_mul_of_nonneg_left hD₀ (show 0 ≤ B * (W ^ 2 + t) from
    mul_nonneg (by dsimp [B]; positivity) (add_nonneg (sq_nonneg _) ht.1))
  have hWt : (2 * W) * ((2 + A) * t) ≤ 8 * ((2 + A) * t) :=
    mul_le_mul_of_nonneg_right (by linarith only [hW₄]) (mul_nonneg (by positivity) ht.1)
  dsimp only [B] at hD ⊢
  nlinarith only [hD, hWt, mul_nonneg hA.le (sq_nonneg W), mul_nonneg hA.le ht.1,
    sq_nonneg W, ht.1]

end Phi44.Proofs
