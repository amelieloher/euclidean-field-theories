module

public import Phi44.Proofs.S1314.Cubic.GaussianMomentum
public import Phi44.Proofs.S1314.Cubic.MomentumThinTail
public import Phi44.Proofs.S1314.Cubic.MultiplierExpansion

/-!
# Dyadic tail estimates for the actual reference sum

The abstract grid estimates apply after substituting the reference
precision and the bounded source multiplier. These give the
regular and thin tails in paper lines 4857–4859.
-/

open Matrix Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Uniform nonnegativity and all three grid tail bounds for the
reference summand, with the normalization of the two-momentum sum. -/
public theorem cubic_reference_tail_bounds (hR : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ t * (N : ℝ) ^ 2 → ∀ u > (0 : ℝ),
      let F := cubicReferenceIntegrand b m N ν t u
      (∀ p q, 0 ≤ F p q) ∧
      u * ((∑ p, ∑ q, F p q) / (N : ℝ) ^ 8) ≤ B ∧
      (∀ R : ℕ, (∑ p, ∑ q, if cubicPairRadius p q ≤ R then F p q else 0) / (N : ℝ) ^ 8 ≤
        B * ((R : ℝ) / N) ^ 2 / u ^ 2) ∧
      (∀ R : ℕ, 0 < R →
        (∑ p, ∑ q, if R ≤ cubicPairRadius p q then F p q else 0) / (N : ℝ) ^ 8 ≤
          B / ((R : ℝ) / N) ^ 2) ∧
      (∀ r R : ℕ, 2 * (r + 1) < R →
        (∑ p, ∑ q, if R ≤ cubicPairRadius p q ∧
          (cubicGridRadius p ≤ r ∨ cubicGridRadius q ≤ r ∨ cubicGridRadius (-p - q) ≤ r)
          then F p q else 0) / (N : ℝ) ^ 8 ≤
          B * (((r : ℝ) + 1) / N) ^ 2 / (((R : ℝ) / N) ^ 4 * u ^ 2)) := by
  obtain ⟨c, hc, K, hK, hR⟩ := hR
  let P := (K * Real.exp (2 * c) * coerciveExpMass (c / 2)) ^ 6
  let a : ℝ := 1 / 72
  have ha : 0 < a := by norm_num [a]
  have hP : 0 < P := pow_pos (mul_pos (mul_pos hK (Real.exp_pos _)) (coerciveExpMass_pos (half_pos hc))) _
  let M := (256000000 / a ^ 4 + 64000000 / a ^ 3 + 4096000000 / a ^ 5 + 3072 / a ^ 3)
  refine ⟨P * M, ?_, ?_⟩
  · dsimp [M]
    positivity
  intro b _ hb ho N _ hN m ν hν t ht hm u hu F
  obtain ⟨_, _, _, _, _, _, hprof, _, hrow, _, _⟩ := (hR b hb ho).1 N hN m ν hν t ht
  have hp (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
      |condMean b 0 m N ν t x y| ≤
        K / ((b : ℝ) ^ m) * Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m) := by
    have h := hprof 0 (Nat.zero_le m) x y
    simp only [Nat.sub_zero, div_eq_mul_inv, mul_assoc] at h ⊢
    exact (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right (by positivity)).trans h)
  let S (p : TorusSite N) := (cubicReferenceSymbol (b := b) m ν t p)⁻¹
  have hS (p : TorusSite N) : a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p :=
    cubic_reference_precision_lower hb ho m hν ht hm p
  have hS₀ (p : TorusSite N) : 0 ≤ S p := (by positivity : 0 ≤ a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans (hS p)
  have hg (p q : TorusSite N) : 0 ≤ cubicGridWeight S u p q :=
    div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hS₀ p)) (inv_nonneg.mpr (hS₀ q)))
      (inv_nonneg.mpr (hS₀ _))) (sq_nonneg _)
  let G (p q : TorusSite N) := F p q / P
  have hF (p q : TorusSite N) : G p q ≤ cubicGridWeight S u p q := by
    have h := cubic_referenceMultiplier_bound m hc hK.le ht.1.le hrow hp (p, q, -p - q)
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [← pow_mul] at hh
    exact (div_le_iff₀ hP).mpr ((mul_le_mul_of_nonneg_right hh (hg p q)).trans_eq (mul_comm ..))
  have hF₀ (p q : TorusSite N) : 0 ≤ F p q := mul_nonneg (sq_nonneg _) (hg p q)
  have hG₀ (p q : TorusSite N) : 0 ≤ G p q := div_nonneg (hF₀ p q) hP.le
  have hFg (p q : TorusSite N) : P * G p q = F p q := by dsimp [G]; field_simp [hP.ne']
  have hsum (C : TorusSite N → TorusSite N → Prop) [DecidableRel C] :
      (∑ p, ∑ q, if C p q then F p q else 0) / (N : ℝ) ^ 8 =
        P * ((∑ p, ∑ q, if C p q then G p q else 0) / (N : ℝ) ^ 8) := by
    rw [← mul_div_assoc]
    simp only [Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> first | exact (hFg ..).symm | rw [mul_zero]
  have h1 : 0 ≤ 256000000 / a ^ 4 := by positivity
  have h2 : 0 ≤ 64000000 / a ^ 3 := by positivity
  have h3 : 0 ≤ 4096000000 / a ^ 5 := by positivity
  have h4 : 0 ≤ 3072 / a ^ 3 := by positivity
  have hM1 : 256000000 / a ^ 4 ≤ M := by dsimp [M]; linarith only [h2, h3, h4]
  have hM2 : 64000000 / a ^ 3 ≤ M := by dsimp [M]; linarith only [h1, h3, h4]
  have hM3 : 4096000000 / a ^ 5 ≤ M := by dsimp [M]; linarith only [h1, h2, h4]
  have hM4 : 3072 / a ^ 3 ≤ M := by dsimp [M]; linarith only [h1, h2, h3]
  refine ⟨hF₀, ?_, ?_, ?_, ?_⟩
  · have h := cubic_momentum_uniform ha hu S hS G hF
    have hs := hsum (fun _ _ => True)
    simp only [ite_true] at hs
    rw [hs, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h hP.le).trans (mul_le_mul_of_nonneg_left hM1 hP.le)
  · intro R
    rw [hsum]
    have h := cubic_momentum_small_ball ha hu S hS G hF hG₀ R
    exact (mul_le_mul_of_nonneg_left h hP.le).trans (by
      calc
        _ ≤ P * (M * ((R : ℝ) / N) ^ 2 / u ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)) (sq_nonneg _)) hP.le
        _ = _ := by ring)
  · intro R hR
    rw [hsum]
    have h := cubic_momentum_large_tail ha hu S hS G hF hG₀ R hR
    exact (mul_le_mul_of_nonneg_left h hP.le).trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hM3 (sq_nonneg _)) hP.le).trans_eq (by ring))
  · intro r R hrR
    rw [hsum]
    have h := cubic_momentum_thin_tail ha hu S hS G hF r R hrR
    calc
      _ ≤ P * ((192 / a) * ((a * ((R : ℝ) / (2 * N)) ^ 2)⁻¹ ^ 2 / u ^ 2) *
          (((r : ℝ) + 1) / N) ^ 2) := mul_le_mul_of_nonneg_left h hP.le
      _ = P * (3072 / a ^ 3 * (((r : ℝ) + 1) / N) ^ 2 / (((R : ℝ) / N) ^ 4 * u ^ 2)) := by
        have hR : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        field_simp [ha.ne', hR, hd, hu.ne']
        ring
      _ ≤ P * (M * (((r : ℝ) + 1) / N) ^ 2 / (((R : ℝ) / N) ^ 4 * u ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM4 (sq_nonneg _)) (by positivity)) hP.le
      _ = _ := by ring

end Phi44.Proofs
