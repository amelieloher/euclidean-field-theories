module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S1011.Cum.QuarticRows
import Phi44.Proofs.S1011.Cum.QuarticJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparing Wick quartics at one torus side

The derivative estimate for the split in Lemma 11.7, paper lines 3700–3702.
-/

public section

open scoped BigOperators Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {b n n' N : ℕ} [NeZero b] [NeZero N] {ν ν' t g g' : ℝ}

private theorem quartic_smooth : ContDiff ℝ ∞ (quarticPart b n N ν t g) := by
  let L (u : TorusSite (b ^ (n - 0) * N)) : TorusField N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj u).comp (condMean b 0 n N ν t).mulVecLin.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun φ => (ν ^ 2 * g / 4) *
    ∑ u, ((L u φ) ^ 4 - 6 * levelZeroCov b n N ν t u u * (L u φ) ^ 2))
  exact contDiff_const.mul (ContDiff.sum fun u _ => ((L u).contDiff.pow 4).sub
    (contDiff_const.mul ((L u).contDiff.pow 2)))

private theorem quartic_sub_jet (k : ℕ) (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k (fun z => quarticPart b n N ν t g z - quarticPart b n' N ν' t g' z) φ xs =
      derivEntry k (quarticPart b n N ν t g) φ xs -
        derivEntry k (quarticPart b n' N ν' t g') φ xs := by
  unfold derivEntry
  rw [fun_iteratedFDeriv_sub_apply
    ((quartic_smooth (b := b) (n := n) (N := N) (ν := ν) (t := t) (g := g)).of_le
      (by simp : (k : WithTop ℕ∞) ≤ ∞)).contDiffAt
    ((quartic_smooth (b := b) (n := n') (N := N) (ν := ν') (t := t) (g := g')).of_le
      (by simp : (k : WithTop ℕ∞) ≤ ∞)).contDiffAt]
  rfl

/-- Two Wick quartics with close weighted profiles and close covariance
entries have close gradients and Hessians. -/
theorem quartic_difference_derivBounds {r B δ : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hδ : 0 < δ)
    (hC : ∀ x y, |refCov b n N ν t x y| ≤ B)
    (hCD : ∀ x y, |refCov b n N ν t x y - refCov b n' N ν' t x y| ≤ δ) :
    let Q := fun ys => ν ^ 2 * g * quarticProfile b n N ν t ys -
      ν' ^ 2 * g' * quarticProfile b n' N ν' t ys
    let P := fun ys => ν' ^ 2 * g' * quarticProfile b n' N ν' t ys
    let H := fun φ => quarticPart b n N ν t g φ - quarticPart b n' N ν' t g' φ
    DerivBound r 1 H ((81 + 3 * B) * norm4 (4 * r) Q + 84 * δ * norm4 (4 * r) P) ∧
    DerivBound r 2 H (3 * ((27 * (2 + Real.exp 1) + B) * norm4 (4 * r) Q +
      (27 * (2 + Real.exp 1) + 1) * δ * norm4 (4 * r) P)) := by
  dsimp only
  let C := refCov b n N ν t
  let D := refCov b n' N ν' t
  let A : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.of fun x y => (C x y - D x y) / δ
  let Q := fun ys => ν ^ 2 * g * quarticProfile b n N ν t ys -
    ν' ^ 2 * g' * quarticProfile b n' N ν' t ys
  let P := fun ys => ν' ^ 2 * g' * quarticProfile b n' N ν' t ys
  have hA (x y : TorusSite N) : |A x y| ≤ 1 := by
    change |(C x y - D x y) / δ| ≤ 1
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ, one_mul]
    exact hCD x y
  have h3A (x y : TorusSite N) : |((3 : ℝ) • A) x y| ≤ 3 := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hA x y) (by norm_num : (0 : ℝ) ≤ 3)
  have h3C (x y : TorusSite N) : |((3 : ℝ) • C) x y| ≤ 3 * B := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (hC x y) (by norm_num)
  constructor
  · intro φ xs
    let x := xs 0
    have hxs : xs = ![x] := by ext j; fin_cases j; rfl
    rw [hxs, quartic_sub_jet, quartic_jet_one, quartic_jet_one]
    have he :
        (∑ a, ∑ d, ∑ e, (ν ^ 2 * g * quarticProfile b n N ν t ![x,a,d,e]) *
          φ a * (φ d * φ e - ((3 : ℝ) • C) d e)) -
        (∑ a, ∑ d, ∑ e, P ![x,a,d,e] * φ a * (φ d * φ e - ((3 : ℝ) • D) d e)) =
        (∑ a, ∑ d, ∑ e, Q ![x,a,d,e] * φ a * (1 * (φ d * φ e) - ((3 : ℝ) • C) d e)) +
        δ * ∑ a, ∑ d, ∑ e, P ![x,a,d,e] * φ a * (0 * (φ d * φ e) - ((3 : ℝ) • A) d e) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun e _ => ?_
      simp only [Q, Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply]
      field_simp [hδ.ne']
      ring
    change |(_ : ℝ) - _| ≤ _
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_pos hδ]
    have h₁ := quartic_row_one hr Q φ x ((3 : ℝ) • C) (s := 1) (by norm_num)
      (mul_nonneg (by norm_num) hB) h3C
    have h₂ := quartic_row_one hr P φ x ((3 : ℝ) • A) (s := 0) (by norm_num)
      (by norm_num) h3A
    calc
      _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hδ.le)
      _ = _ := by
        change _ = ((81 + 3 * B) * norm4 (4 * r) Q +
          84 * δ * norm4 (4 * r) P) * envGrowth r 1 ![x] φ
        ring
  · intro φ xs
    let x := xs 0
    let y := xs 1
    have hxs : xs = ![x,y] := by ext j; fin_cases j <;> rfl
    rw [hxs, quartic_sub_jet, quartic_jet_two, quartic_jet_two, ← mul_sub]
    have he :
        (∑ a, ∑ d, (ν ^ 2 * g * quarticProfile b n N ν t ![x,y,a,d]) *
          (φ a * φ d - C a d)) -
        (∑ a, ∑ d, P ![x,y,a,d] * (φ a * φ d - D a d)) =
        (∑ a, ∑ d, Q ![x,y,a,d] * (1 * (φ a * φ d) - C a d)) +
        δ * ∑ a, ∑ d, P ![x,y,a,d] * (0 * (φ a * φ d) - A a d) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      simp only [Q, A, Matrix.of_apply]
      field_simp [hδ.ne']
      ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num))
    rw [abs_mul, abs_of_pos hδ]
    have h₁ := quartic_row_two hr Q φ x y C (s := 1) (by norm_num) hB hC
    have h₂ := quartic_row_two hr P φ x y A (s := 0) (by norm_num) zero_le_one hA
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hδ.le)) (by norm_num)
      _ = _ := by
        change _ = (3 * ((27 * (2 + Real.exp 1) + B) * norm4 (4 * r) Q +
          (27 * (2 + Real.exp 1) + 1) * δ * norm4 (4 * r) P)) * envGrowth r 1 ![x,y] φ
        ring

end Phi44.Proofs.Cum
