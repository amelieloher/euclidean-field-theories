module

public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Proofs.S1011.Qdiff.Reference
import Phi44.Proofs.S1011.Qdiff.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reference coefficients in the quartic comparison

Uniform bounds for the weighted profile and covariance differences in
Lemma 11.7, paper line 3702.
-/

public section

open scoped Matrix

namespace Phi44.Proofs.Cum

private theorem quartic_prefactor {ν ν' g g' : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2) (hg' : g' ∈ Set.Icc (0 : ℝ) 1) :
    |ν ^ 2 * g - ν' ^ 2 * g'| ≤ 4 * (|ν - ν'| + |g - g'|) := by
  have hn : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hn' : 0 ≤ ν' := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν'.1
  have hp : 0 ≤ ν + ν' := add_nonneg hn hn'
  have hu : ν + ν' ≤ 4 := by linarith only [hν.2, hν'.2]
  have hν₂ : ν ^ 2 ≤ 4 := by nlinarith only [mul_nonneg hn (sub_nonneg.mpr hν.2), hν.2]
  rw [show ν ^ 2 * g - ν' ^ 2 * g' =
    ν ^ 2 * (g - g') + (ν - ν') * (ν + ν') * g' by ring]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul, abs_of_nonneg (sq_nonneg ν), abs_of_nonneg hp, abs_of_nonneg hg'.1]
  calc
    _ ≤ 4 * |g - g'| + |ν - ν'| * 4 * 1 := by gcongr <;> first | exact hν₂ | exact hu | exact hg'.2 | exact hg'.1
    _ = _ := by ring

/-- At the common side, the covariance difference costs one coordinate
difference plus the error from changing levels. The profile difference
also retains the coupling in the level-change term. -/
theorem quartic_reference_comparison (hRef : GaussianReference.Stmt) (hLong : ConsecutiveLevels.Stmt)
    (hTotal : ReferenceTotals.partRef.Stmt) :
    ∃ c > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ K > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N], Even N → ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ t * (N : ℝ) ^ 2 → ∀ ν ν' : ℝ, ν ∈ Set.Icc (1 / 2 : ℝ) 2 → ν' ∈ Set.Icc (1 / 2 : ℝ) 2 →
      ∀ g g' : ℝ, 0 ≤ g' → g' ≤ 1 →
      let P := quarticProfile b n N ν t
      let P' := quarticProfile b (n - 1) N ν' t
      let C := refCov b n N ν t
      let C' := refCov b (n - 1) N ν' t
      let s := ((b : ℝ) ^ n) ^ (-c)
      (∀ x y, |C x y| ≤ K) ∧ (∀ x y, |C x y - C' x y| ≤ K * (|ν - ν'| + s)) ∧
      norm4 r (fun ys => ν' ^ 2 * g' * P' ys) ≤ K * g' ∧
      norm4 r (fun ys => ν ^ 2 * g * P ys - ν' ^ 2 * g' * P' ys) ≤
        K * (|ν - ν'| + |g - g'| + g' * s) := by
  obtain ⟨c, hc, d, hd, hL⟩ := hLong
  obtain ⟨a, ha, U, hU, hP⟩ := Phi44.Proofs.qdiff_profile_norm_bounds hRef
  obtain ⟨_, _, B, hB, hCov⟩ := hRef
  obtain ⟨V, hV, hMove⟩ := Phi44.Proofs.qdiff_covariance_stiffness hTotal
  refine ⟨c, hc, min a d, lt_min ha hd, fun r hr b _ hb ho => ?_⟩
  have hrA : r ∈ Set.Ioc (0 : ℝ) a := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hrD : r ∈ Set.Ioc (0 : ℝ) d := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  obtain ⟨W, hW, _, hLv⟩ := hL r hrD b hb ho
  let L := U * convexExpMass (r / 4) ^ 4
  have hL₀ : 0 ≤ L := mul_nonneg hU.le (by positivity)
  let K := B + V + W + 8 * L + 4 * W
  have hK : 0 < K := by dsimp [K]; linarith only [hB, hV, hW, hL₀]
  refine ⟨K, hK, fun N _ hN n hn t ht hsize ν ν' hν hν' g g' hg' hsmall => ?_⟩
  dsimp only
  let P := quarticProfile b n N ν t
  let R := quarticProfile b n N ν' t
  let P' := quarticProfile b (n - 1) N ν' t
  let s := ((b : ℝ) ^ n) ^ (-c)
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have ⟨hP₀, hPR⟩ := hP r hrA b hb ho N hN n t ht ν hν ν' hν'
  have hP' : norm4 r P' ≤ L := (hP r hrA b hb ho N hN (n - 1) t ht ν' hν' ν' hν').1
  have ⟨hLC, hLP⟩ := hLv N hN n hn ν' hν' t ht
  have hν'₀ : 0 ≤ ν' := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν'.1
  have hν'₂ : ν' ^ 2 ≤ 4 := by nlinarith only [mul_nonneg hν'₀ (sub_nonneg.mpr hν'.2), hν'.2]
  have hcoef : |ν' ^ 2 * g'| ≤ 4 * g' := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg ν') hg')]
    exact mul_le_mul_of_nonneg_right hν'₂ hg'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have hc₀ : 1 ≤ (1 + torusDist x y) ^ 2 := by
      nlinarith only [(show 0 ≤ torusDist x y from Real.sqrt_nonneg _), sq_nonneg (torusDist x y)]
    exact (((hCov b hb ho).1 N hN n ν hν t ht).2.2.2.2.2.2.2.1 hsize x y).trans
      ((div_le_self hB.le hc₀).trans (by dsimp [K]; linarith only [hV, hW, hL₀]))
  · intro x y
    refine (abs_sub_le _ (refCov b n N ν' t x y) _).trans ?_
    have h := add_le_add (hMove b hb ho N hN n t ht hsize ν hν ν' hν' x y) (hLC x y)
    refine h.trans ?_
    change V * |ν - ν'| + W * s ≤ K * (|ν - ν'| + s)
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hB, hW, hL₀]) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hB, hV, hW, hL₀]) hs.le)
  · refine (Phi44.Proofs.qdiff_norm_mul_bound hcoef hL₀ hP').trans ?_
    rw [mul_right_comm 4]
    exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hB, hV, hW, hL₀]) hg'
  · have he : (fun ys => ν ^ 2 * g * P ys - ν' ^ 2 * g' * P' ys) =
        fun ys => (ν ^ 2 * g - ν' ^ 2 * g') * P ys +
          ν' ^ 2 * g' * (P ys - R ys) + ν' ^ 2 * g' * (R ys - P' ys) := by
      funext ys
      ring
    change norm4 r (fun ys => ν ^ 2 * g * P ys - ν' ^ 2 * g' * P' ys) ≤ _
    rw [he]
    have h₁ := Phi44.Proofs.qdiff_norm_mul_bound (quartic_prefactor (g := g) hν hν' ⟨hg', hsmall⟩) hL₀ hP₀
    have h₂ := Phi44.Proofs.qdiff_norm_mul_bound hcoef (mul_nonneg hL₀ (abs_nonneg _)) hPR
    have h₃ := Phi44.Proofs.qdiff_norm_mul_bound hcoef (mul_nonneg hW.le hs.le) hLP
    refine (Phi44.Proofs.qdiff_norm_triangle.trans
      (add_le_add (Phi44.Proofs.qdiff_norm_triangle.trans (add_le_add h₁ h₂)) h₃)).trans ?_
    change 4 * (|ν - ν'| + |g - g'|) * L + 4 * g' * (L * |ν - ν'|) +
      4 * g' * (W * s) ≤ K * (|ν - ν'| + |g - g'| + g' * s)
    have h₂' : 4 * g' * (L * |ν - ν'|) ≤ 4 * L * |ν - ν'| := by
      have hh := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hL₀ (abs_nonneg (ν - ν')))
      nlinarith only [hh]
    have hK₁ : 8 * L ≤ K := by dsimp [K]; linarith only [hB, hV, hW]
    have hK₂ : 4 * W ≤ K := by dsimp [K]; linarith only [hB, hV, hW, hL₀]
    have hd₀ := mul_le_mul_of_nonneg_right hK₁ (abs_nonneg (ν - ν') : 0 ≤ |ν - ν'|)
    have hg₀ := mul_le_mul_of_nonneg_right hK₁ (abs_nonneg (g - g') : 0 ≤ |g - g'|)
    have hw₀ := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg hg' hs.le)
    nlinarith only [h₂', hd₀, hg₀, hw₀, mul_nonneg hL₀ (abs_nonneg (g - g'))]

end Phi44.Proofs.Cum
