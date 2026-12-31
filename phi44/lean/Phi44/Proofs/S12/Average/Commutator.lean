module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Proofs.S12.Average.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving the polynomial weight through a link

The pointwise commutator in Step 6, paper lines 4273–4282. A cutoff in the
weight gives the same linear recurrence as Hölder after normalization.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.Average

private theorem cubic_split {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    u ^ 3 ≤ u ^ 4 / t + t ^ 3 := by
  by_cases h : u ≤ t
  · exact (pow_le_pow_left₀ hu h 3).trans (le_add_of_nonneg_left (div_nonneg (pow_nonneg hu _) ht.le))
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge h) (pow_nonneg hu 3)
    have h₀ : u ^ 3 ≤ u ^ 4 / t := by
      apply (le_div_iff₀ ht).mpr
      rw [pow_succ]
      exact hh
    exact h₀.trans (le_add_of_nonneg_right (pow_nonneg ht.le _))

/-- If the weight arguments differ by at most (s) times the spatial
link distance, then the commutator is bounded by the original weight and
an error of size (s^{3/4}), times polynomial factors in the link distance.
Here (s=t^4). -/
public theorem quartic_weight_link_step {r r' t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (hr : |r' - r| ≤ t ^ 4 * d) :
    |(max (r' - 1) 0) ^ 4 - (max (r - 1) 0) ^ 4| ≤
      16 * (t ^ 3 * d * (max (r - 1) 0) ^ 4 + t ^ 7 * d + t ^ 16 * d ^ 4) := by
  let u := max (r - 1) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hs : 0 ≤ t ^ 4 * d := mul_nonneg (pow_nonneg ht.le _) hd
  calc
    _ ≤ 16 * |r' - r| * (u ^ 3 + |r' - r| ^ 3) := quartic_weight_sub_le r r'
    _ ≤ 16 * (t ^ 4 * d) * (u ^ 3 + (t ^ 4 * d) ^ 3) := by
      gcongr
    _ ≤ 16 * (t ^ 4 * d) * ((u ^ 4 / t + t ^ 3) + (t ^ 4 * d) ^ 3) :=
      mul_le_mul_of_nonneg_left (add_le_add (cubic_split hu ht) le_rfl) (by positivity)
    _ = _ := by field_simp [ht.ne']; ring

/-- The unweighted Schur estimate in the form needed for the
commutator, tested with the output vector itself. -/
public theorem schur_output_sq_le (hS : SchurTest.Stmt)
    {U V : Type} [Fintype U] [Fintype V] (K : Matrix V U ℝ) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hrow : ∀ y, ∑ u, |K y u| ≤ α)
    (hcol : ∀ u, ∑ y, |K y u| ≤ β) (a : U → ℝ) :
    ∑ y, (K *ᵥ a) y ^ 2 ≤ α * β * ∑ u, a u ^ 2 := by
  let b := K *ᵥ a
  let A := ∑ y, b y ^ 2
  let B := ∑ u, a u ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hαβ : 0 ≤ α * β := mul_nonneg hα hβ
  have h := hS V U K (fun _ => 1) (fun _ => 1) α β (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun y => by simpa only [mul_one] using hrow y) (fun u => by simpa only [mul_one] using hcol u) b a
  have he : b ⬝ᵥ (K *ᵥ a) = A := by simp only [A, b, dotProduct, pow_two]
  rw [he, abs_of_nonneg hA] at h
  change A ≤ Real.sqrt (α * β) * Real.sqrt A * Real.sqrt B at h
  rcases hA.eq_or_lt with hA₀ | hA₀
  · change A ≤ α * β * B
    rw [← hA₀]
    exact mul_nonneg hαβ hB
  have hroot := Real.sqrt_pos.mpr hA₀
  have h' : Real.sqrt A ≤ Real.sqrt (α * β) * Real.sqrt B := by
    apply (mul_le_mul_iff_right₀ hroot).mp
    rw [← sq, Real.sq_sqrt hA]
    convert h using 1
    ring
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg A) h' 2
  rw [Real.sq_sqrt hA, mul_pow, Real.sq_sqrt hαβ, Real.sq_sqrt hB] at hh
  exact hh

end Phi44.Proofs.Average
