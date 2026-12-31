module

public import Phi44.Proofs.S1314.Cubic.ProfileMultiplier
public import Phi44.Proofs.S1314.Cubic.FourierResolvent
import Phi44.Proofs.S7.Ref.ProfileDistance

/-!
# The Fourier transform of the Wick source

Summing the rank-one source tensors gives the three profile factors.
Their average over all fine sites agrees with the normalization in
line 4851 on the zero-total-momentum sector.
-/

open Matrix Finset Complex
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

@[expose] public noncomputable def cubicReferenceMultiplier (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N]
    (ν t : ℝ) (p : TorusSite N × TorusSite N × TorusSite N) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * cubicTensorTransform (fun x => (cubicReferenceSource b m N ν t x : ℂ)) p

/-- Substituting the constant row sum gives the discrete profile
average with the total number of fine sites in the denominator. -/
public theorem cubic_referenceMultiplier_average {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hrow : (condMean b 0 m N ν t *ᵥ fun _ => 1) =
      fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹)
    (p : TorusSite N × TorusSite N × TorusSite N) :
    let s := b ^ m
    let J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ := condMean b 0 m N ν t
    cubicReferenceMultiplier b m N ν t p =
      ((1 + tau b m * t : ℝ) : ℂ)⁻¹ * ((s : ℂ) * (N : ℂ))⁻¹ ^ 4 *
        ∑ x, cubicProfileRow J x p.1 * cubicProfileRow J x p.2.1 * cubicProfileRow J x p.2.2 := by
  intro s J
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne b))
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let a := ((1 + tau b m * t : ℝ) : ℂ)⁻¹
  let w (x : TorusSite (s * N)) (q : TorusSite N) := ∑ y, (J x y : ℂ) * conj (formWave q y)
  have he (x : TorusSite (s * N)) (q : TorusSite N) : cubicProfileRow J x q = (s : ℂ) * w x q := rfl
  have hsrc (y : TorusSite N × TorusSite N × TorusSite N) :
      (cubicReferenceSource b m N ν t y : ℂ) =
        ∑ x : TorusSite (s * N), (((N : ℂ) ^ 2)⁻¹ * (s : ℂ)⁻¹ * a) *
          ((J x y.1 : ℂ) * (J x y.2.1 : ℂ) * (J x y.2.2 : ℂ)) := by
    simp only [cubicReferenceSource, cubicSourceKernel, cubicRankOne, hrow, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, Nat.cast_pow, a, J, s]
    exact sum_congr rfl fun _ _ => by ring
  have hsep (x : TorusSite (s * N)) :
      (∑ y : TorusSite N × TorusSite N × TorusSite N,
        ((J x y.1 : ℂ) * (J x y.2.1 : ℂ) * (J x y.2.2 : ℂ)) * conj (cubicTensorWave p y)) =
      w x p.1 * w x p.2.1 * w x p.2.2 := by
    have h (i j k : TorusSite N) :
        ((J x i : ℂ) * (J x j : ℂ) * (J x k : ℂ)) *
          (conj (formWave p.1 i) * conj (formWave p.2.1 j) * conj (formWave p.2.2 k)) =
        ((J x i : ℂ) * conj (formWave p.1 i)) *
          (((J x j : ℂ) * conj (formWave p.2.1 j)) * ((J x k : ℂ) * conj (formWave p.2.2 k))) := by ring
    simp only [Fintype.sum_prod_type, cubicTensorWave, map_mul]
    simp_rw [h]
    let U (i : TorusSite N) := (J x i : ℂ) * conj (formWave p.1 i)
    let V (j : TorusSite N) := (J x j : ℂ) * conj (formWave p.2.1 j)
    let W (k : TorusSite N) := (J x k : ℂ) * conj (formWave p.2.2 k)
    change (∑ i, ∑ j, ∑ k, U i * (V j * W k)) = (∑ i, U i) * (∑ j, V j) * ∑ k, W k
    simp only [← mul_sum, ← sum_mul]
    rw [mul_assoc]
  simp only [cubicReferenceMultiplier, cubicTensorTransform, hsrc, Finset.sum_mul, he]
  rw [sum_comm]
  have hinner (x : TorusSite (s * N)) :
      (∑ y : TorusSite N × TorusSite N × TorusSite N, (((N : ℂ) ^ 2)⁻¹ * (s : ℂ)⁻¹ * a) *
        ((J x y.1 : ℂ) * (J x y.2.1 : ℂ) * (J x y.2.2 : ℂ)) * conj (cubicTensorWave p y)) =
      (((N : ℂ) ^ 2)⁻¹ * (s : ℂ)⁻¹ * a) * (w x p.1 * w x p.2.1 * w x p.2.2) := by
    simp_rw [mul_assoc (((N : ℂ) ^ 2)⁻¹ * (s : ℂ)⁻¹ * a), ← mul_sum, hsep]
  simp_rw [hinner]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change ((N : ℂ) ^ 2)⁻¹ * ((((N : ℂ) ^ 2)⁻¹ * (s : ℂ)⁻¹ * a) *
    (w x p.1 * w x p.2.1 * w x p.2.2)) = a * ((s : ℂ) * (N : ℂ))⁻¹ ^ 4 *
    (((s : ℂ) * w x p.1) * ((s : ℂ) * w x p.2.1) * ((s : ℂ) * w x p.2.2))
  field_simp [hs, hN]

/-- The normalized source transform is uniformly bounded when the
profiles decay and the fine-to-coarse row sum has the reference value. -/
public theorem cubic_referenceMultiplier_bound {b : ℕ} [NeZero b] (m : ℕ) {ν t c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hrow : (condMean b 0 m N ν t *ᵥ fun _ => 1) =
      fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹)
    (hJ : ∀ (x : TorusSite (b ^ m * N)) y, |condMean b 0 m N ν t x y| ≤
      K / ((b : ℝ) ^ m) * Real.exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m))
    (p : TorusSite N × TorusSite N × TorusSite N) :
    ‖cubicReferenceMultiplier b m N ν t p‖ ≤ (K * Real.exp (2 * c) * coerciveExpMass (c / 2)) ^ 3 := by
  let s := b ^ m
  let J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ := condMean b 0 m N ν t
  let B := K * Real.exp (2 * c) * coerciveExpMass (c / 2)
  have : NeZero s := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have hB : 0 ≤ B := by dsimp [B]; unfold coerciveExpMass; positivity
  have hrw (x : TorusSite (s * N)) (q : TorusSite N) : ‖cubicProfileRow J x q‖ ≤ B := by
    obtain ⟨y, _, _, _, hy⟩ := profileOffset_exists x
    exact (cubic_profileRow_bound (s := s) hc hK J (by simpa only [J, s, Nat.cast_pow] using hJ) x y hy q).1
  have hτ : 0 ≤ tau b m := by unfold tau; positivity
  have hpos : 1 ≤ 1 + tau b m * t := le_add_of_nonneg_right (mul_nonneg hτ ht)
  rw [cubic_referenceMultiplier_average m hrow p]
  change ‖((1 + tau b m * t : ℝ) : ℂ)⁻¹ * ((s : ℂ) * (N : ℂ))⁻¹ ^ 4 *
    ∑ x, cubicProfileRow J x p.1 * cubicProfileRow J x p.2.1 * cubicProfileRow J x p.2.2‖ ≤ B ^ 3
  have hsN : (0 : ℝ) < (s : ℝ) * (N : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos s)) (Nat.cast_pos.mpr (NeZero.pos N))
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hpos)]
  have hn : (1 + tau b m * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpos
  let U (x : TorusSite (s * N)) := cubicProfileRow J x p.1 * cubicProfileRow J x p.2.1 * cubicProfileRow J x p.2.2
  have hU (x : TorusSite (s * N)) : ‖U x‖ ≤ B ^ 3 := by
    simp only [U, norm_mul, show B ^ 3 = B * B * B by ring]
    exact mul_le_mul (mul_le_mul (hrw x p.1) (hrw x p.2.1) (norm_nonneg _) hB)
      (hrw x p.2.2) (norm_nonneg _) (mul_nonneg hB hB)
  have hc' : (Fintype.card (TorusSite (s * N)) : ℝ) = ((s : ℝ) * (N : ℝ)) ^ 4 := by
    simp only [TorusSite, Fintype.card_pi, ZMod.card, prod_const,
      Finset.card_fin, Nat.cast_pow, Nat.cast_mul]
  have hU' : ‖∑ x, U x‖ ≤ ((s : ℝ) * (N : ℝ)) ^ 4 * B ^ 3 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hU x).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hc']
  change (1 + tau b m * t)⁻¹ * ((s : ℝ) * (N : ℝ))⁻¹ ^ 4 * ‖∑ x, U x‖ ≤ B ^ 3
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity)) hU'
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [one_mul, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsN.ne'), one_mul]

end Phi44.Proofs
