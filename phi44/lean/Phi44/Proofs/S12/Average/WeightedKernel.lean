module

public import Phi44.Proofs.S12.Average.EmbedGeometry
public import Phi44.Proofs.S12.Average.Commutator
import Phi44.Proofs.S12.OneLink.Kernel
public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Complex.Exponential

/-!
# An exponentially summable kernel for the polynomial commutator

The two Schur sums in Step 6 (paper lines 4280–4282) are bounded
uniformly in the torus size. The polynomial factors in the link
distance are absorbed by reducing the exponent.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.Average

private theorem abs_dist_sub_le {N : ℕ} [NeZero N] (x u v : TorusSite N) :
    |torusDist x v - torusDist x u| ≤ torusDist u v := by
  apply abs_le.mpr
  have ha := coercive_dist_triangle x u v
  have hb := coercive_dist_triangle x v u
  rw [coercive_dist_comm v u] at hb
  exact ⟨by linarith only [hb], by linarith only [ha]⟩

private theorem poly_decay {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) :
    (d + d ^ 4) * Real.exp (-ρ * d) ≤
      (1 / (ρ / 2) + 24 / (ρ / 2) ^ 4) * Real.exp (-(ρ / 2) * d) := by
  let a := ρ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hp (n : ℕ) :
      d ^ n * Real.exp (-ρ * d) ≤ (n.factorial : ℝ) / a ^ n * Real.exp (-a * d) := by
    have hh := Real.pow_div_factorial_le_exp (a * d) (mul_nonneg ha.le hd) n
    rw [mul_pow, div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))] at hh
    have hx : d ^ n ≤ ((n.factorial : ℝ) / a ^ n) * Real.exp (a * d) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (pow_pos ha n)).mpr (by simpa only [mul_comm] using hh)
    refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, show a * d + -ρ * d = -a * d by dsimp [a]; ring]
  rw [add_mul, add_mul]
  have h1 := hp 1
  have h4 := hp 4
  norm_num [Nat.factorial, a] at h1 h4 ⊢
  exact add_le_add h1 h4

private noncomputable def kernelPrefactor (C ρ : ℝ) : ℝ := 256 * C * (1 / (ρ / 2) + 24 / (ρ / 2) ^ 4)

private noncomputable def decayKernel {b N : ℕ} [NeZero b] [NeZero N]
    (C ρ : ℝ) : Matrix (TorusSite N) (TorusSite (b * N)) ℝ :=
  fun y u => kernelPrefactor C ρ * Real.exp (-(ρ / 2) * torusDist u (scaleSite b y))

private theorem kernel_nonneg {b N : ℕ} [NeZero b] [NeZero N]
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (y : TorusSite N) (u : TorusSite (b * N)) :
    0 ≤ decayKernel C ρ y u := by unfold decayKernel kernelPrefactor; positivity

/-- The uniform row and column bound of the exponentially decaying kernel. -/
@[expose] public noncomputable def commutatorKernelBound (C ρ : ℝ) : ℝ :=
  1 + (256 * C * (1 / (ρ / 2) + 24 / (ρ / 2) ^ 4)) * coerciveExpMass (ρ / 2)

public theorem commutatorKernelBound_pos {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) :
    0 < commutatorKernelBound C ρ := by
  have hh := coerciveExpMass_pos (show 0 < ρ / 2 by positivity)
  unfold commutatorKernelBound
  positivity

/-- The weight difference times the link is bounded by an exponential
kernel applied to the weighted row and to the unweighted row. -/
public theorem weighted_link_kernel {b N L : ℕ} [NeZero b] [NeZero N] [NeZero L]
    {C ρ t R : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (ht : 0 < t) (ht₁ : t ≤ 1) (hR : 0 < R)
    (x : TorusSite L) (i : TorusSite (b * N) → TorusSite L) (j : TorusSite N → TorusSite L)
    (hij : ∀ u y, torusDist (i u) (j y) ≤ R * (2 * t ^ 4 * torusDist u (scaleSite b y))) :
    let w z := (max (torusDist x z / R - 1) 0) ^ 4
    let B := commutatorKernelBound C ρ
    ∃ K : Matrix (TorusSite N) (TorusSite (b * N)) ℝ,
      (∀ y u, 0 ≤ K y u) ∧ (∀ y, ∑ u, |K y u| ≤ B) ∧ (∀ u, ∑ y, |K y u| ≤ B) ∧
        ∀ (s : ℝ) (u : TorusSite (b * N)) (y : TorusSite N),
          |s| ≤ C * Real.exp (-ρ * torusDist u (scaleSite b y)) →
          |(w (j y) - w (i u)) * s| ≤ K y u * (t ^ 3 * w (i u) + t ^ 7) := by
  intro w B
  let P := kernelPrefactor C ρ
  have hr : 0 < ρ / 2 := by positivity
  have hP : 0 ≤ P := by dsimp [P, kernelPrefactor]; positivity
  let K : Matrix (TorusSite N) (TorusSite (b * N)) ℝ := decayKernel C ρ
  have hk (y : TorusSite N) (u : TorusSite (b * N)) : 0 ≤ K y u := kernel_nonneg hC hρ y u
  refine ⟨K, hk, ?_, ?_, ?_⟩
  · intro y
    simp_rw [abs_of_nonneg (hk y _)]
    simp only [K, decayKernel, ← Finset.mul_sum]
    simp_rw [coercive_dist_comm _ (scaleSite b y)]
    exact (mul_le_mul_of_nonneg_left (coercive_sum_exp _ hr (scaleSite b y)) hP).trans
      (le_add_of_nonneg_left zero_le_one)
  · intro u
    simp_rw [abs_of_nonneg (hk _ u)]
    simp only [K, decayKernel, ← Finset.mul_sum]
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply mul_le_mul_of_nonneg_left _ hP
    exact (oneLink_sum_scale_le (fun z => Real.exp (-(ρ / 2) * torusDist u z))
      (fun z => (Real.exp_pos _).le)).trans (coercive_sum_exp _ hr u)
  · intro s u y hs
    let d := torusDist u (scaleSite b y)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hdiff : |torusDist x (j y) / R - torusDist x (i u) / R| ≤ t ^ 4 * (2 * d) := by
      rw [← sub_div, abs_div, abs_of_pos hR]
      apply (div_le_iff₀ hR).mpr
      exact (abs_dist_sub_le x (i u) (j y)).trans ((hij u y).trans_eq (by dsimp [d]; ring))
    have hw : 0 ≤ w (i u) := pow_nonneg (le_max_right _ _) _
    have hT : t ^ 16 ≤ t ^ 7 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
    have hwDiff : |w (j y) - w (i u)| ≤ 256 * (d + d ^ 4) * (t ^ 3 * w (i u) + t ^ 7) := by
      refine (quartic_weight_link_step ht (mul_nonneg (by norm_num) hd) hdiff).trans ?_
      change 16 * (t ^ 3 * (2 * d) * w (i u) + t ^ 7 * (2 * d) + t ^ 16 * (2 * d) ^ 4) ≤ _
      have ht' := mul_le_mul_of_nonneg_right hT (pow_nonneg hd 4)
      have hd' := mul_nonneg (pow_nonneg hd 4) (mul_nonneg (pow_nonneg ht.le 3) hw)
      have h₁ := mul_nonneg hd (mul_nonneg (pow_nonneg ht.le 3) hw)
      have h₂ := mul_nonneg hd (pow_nonneg ht.le 7)
      nlinarith only [ht', hd', h₁, h₂]
    rw [abs_mul]
    calc
      _ ≤ (256 * (d + d ^ 4) * (t ^ 3 * w (i u) + t ^ 7)) * (C * Real.exp (-ρ * d)) :=
        mul_le_mul hwDiff hs (abs_nonneg _) (by positivity)
      _ = 256 * C * ((d + d ^ 4) * Real.exp (-ρ * d)) * (t ^ 3 * w (i u) + t ^ 7) := by ring
      _ ≤ _ := by
        apply le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (poly_decay hρ hd) (by positivity)) (by positivity))
        dsimp only [K, decayKernel, kernelPrefactor, d]
        exact le_of_eq (by ring)

end Phi44.Proofs.Average
