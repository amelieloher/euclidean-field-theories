module

public import Phi44.Defs.S7.Torus
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Localization of the bond term

The cutoff sum at lines 5285–5288 uses a family whose squares add to
a constant, including the complementary cutoff. The following
identity computes the resulting error on a nearest-neighbor bond.
-/

open scoped ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem bond_expansion (p q : ℝ) (u v : ℂ) :
    ‖(p : ℂ) * u - (q : ℂ) * v‖ ^ 2 =
      p ^ 2 * ‖u‖ ^ 2 + q ^ 2 * ‖v‖ ^ 2 - 2 * p * q * (conj u * v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The finite partition identity for the bond term in (e.cutoffs). -/
public theorem localize_bond_sq {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (u v : ℂ) (A : ℝ) (hp : ∑ i, p i ^ 2 = A) (hq : ∑ i, q i ^ 2 = A) :
    (∑ i, ‖(p i : ℂ) * u - (q i : ℂ) * v‖ ^ 2) =
      A * ‖u - v‖ ^ 2 + (∑ i, (p i - q i) ^ 2) * (conj u * v).re := by
  have he (i : ι) : 2 * p i * q i = p i ^ 2 + q i ^ 2 - (p i - q i) ^ 2 := by ring
  have hsum : (∑ i, 2 * p i * q i) = A + A - ∑ i, (p i - q i) ^ 2 := by
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq]
  simp only [bond_expansion, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp, hq]
  rw [hsum]
  have h := bond_expansion 1 1 u v
  norm_num only [Complex.ofReal_one, one_mul, one_pow] at h
  rw [h]
  ring

/-- Localizing the bond costs at most the cutoff energy times the
arithmetic mean of the squared endpoint norms. -/
public theorem localize_bond_le {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (u v : ℂ) (A K : ℝ) (hp : ∑ i, p i ^ 2 = A) (hq : ∑ i, q i ^ 2 = A)
    (hK : ∑ i, (p i - q i) ^ 2 ≤ K) :
    (∑ i, ‖(p i : ℂ) * u - (q i : ℂ) * v‖ ^ 2) ≤
      A * ‖u - v‖ ^ 2 + (K / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [localize_bond_sq p q u v A hp hq]
  have h : (conj u * v).re ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    have he := bond_expansion 1 1 u v
    norm_num only [Complex.ofReal_one, one_mul, one_pow] at he
    linarith only [he, sq_nonneg ‖u - v‖]
  apply add_le_add_right
  calc
    _ ≤ (∑ i, (p i - q i) ^ 2) * ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ K * ((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by ring


/-- The diagonal part of the one-form energy is unchanged when the
sum of squared cutoffs is constant, and the bond part costs the
cutoff gradient energy times the field's squared norm. -/
public theorem localize_spatial_energy {ι : Type*} [Fintype ι] {L : ℕ} [NeZero L]
    (χ : ι → TorusSite L → ℝ) (u : TorusSite L → ℂ) (D : TorusSite L → ℝ)
    (A K : ℝ) (hχ : ∀ x, ∑ i, χ i x ^ 2 = A)
    (hK : ∀ x (k : Fin 4), ∑ i, (χ i (x + unitSite k) - χ i x) ^ 2 ≤ K) :
    (∑ i, ((∑ x, ∑ k : Fin 4, ‖(χ i (x + unitSite k) : ℂ) * u (x + unitSite k) -
        (χ i x : ℂ) * u x‖ ^ 2) + ∑ x, D x * ‖(χ i x : ℂ) * u x‖ ^ 2)) ≤
      A * ((∑ x, ∑ k : Fin 4, ‖u (x + unitSite k) - u x‖ ^ 2) + ∑ x, D x * ‖u x‖ ^ 2) +
        4 * K * ∑ x, ‖u x‖ ^ 2 := by
  have hdiag : (∑ i, ∑ x, D x * ‖(χ i x : ℂ) * u x‖ ^ 2) =
      A * ∑ x, D x * ‖u x‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum, ← Finset.sum_mul, hχ]
    ring
  let B (i : ι) (x : TorusSite L) (k : Fin 4) :=
    ‖(χ i (x + unitSite k) : ℂ) * u (x + unitSite k) - (χ i x : ℂ) * u x‖ ^ 2
  have hbond : (∑ i, ∑ x, ∑ k, B i x k) ≤
      ∑ x, ∑ k : Fin 4, (A * ‖u (x + unitSite k) - u x‖ ^ 2 +
        (K / 2) * (‖u (x + unitSite k)‖ ^ 2 + ‖u x‖ ^ 2)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => localize_bond_le
      (fun i => χ i (x + unitSite k)) (fun i => χ i x)
      (u (x + unitSite k)) (u x) A K (hχ _) (hχ _) (hK x k)
  have he : (∑ x, ∑ k : Fin 4, (K / 2) * (‖u (x + unitSite k)‖ ^ 2 + ‖u x‖ ^ 2)) =
      4 * K * ∑ x, ‖u x‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have hshift (k : Fin 4) : (∑ x, ‖u (x + unitSite k)‖ ^ 2) = ∑ x, ‖u x‖ ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun x => ‖u x‖ ^ 2)
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  simp only [Finset.sum_add_distrib] at hbond
  rw [he] at hbond
  simp only [← Finset.mul_sum] at hbond
  rw [Finset.sum_add_distrib, hdiag, mul_add]
  have hh := add_le_add_right hbond (A * ∑ x, D x * ‖u x‖ ^ 2)
  change (∑ i, ∑ x, ∑ k, B i x k) + _ ≤ _
  linarith only [hh]

end Phi44.Proofs.TwoGrad
