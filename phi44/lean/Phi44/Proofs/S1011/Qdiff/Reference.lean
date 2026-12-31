module

public import Phi44.Proofs.S1011.Qdiff.Norm
public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.FinCases
import Phi44.Proofs.S8b.Coef.ProfileStiffness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform reference profile and covariance bounds for the comparisons
in paper lines 3652–3658. -/

open Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem qdiff_profile_env {r a : ℝ} (hr : 0 ≤ r) (ha : r ≤ a)
    (xs : Fin 4 → TorusSite N) :
    exp (-a * (torusDist1 (xs 0) (xs 1) + torusDist1 (xs 0) (xs 2) +
      torusDist1 (xs 0) (xs 3))) ≤ env r 1 xs := by
  simp only [env, Pi.one_apply, one_mul]
  refine le_trans ?_ (single_le_sum (f := fun z => exp (-r * ∑ j, torusDist z (xs j)))
    (fun _ _ => exp_nonneg _) (mem_univ (xs 0)))
  apply exp_le_exp.mpr
  rw [Fin.sum_univ_four, coercive_dist_self, zero_add]
  have h := add_le_add (add_le_add (levels_dist_le_dist1 (xs 0) (xs 1))
    (levels_dist_le_dist1 (xs 0) (xs 2))) (levels_dist_le_dist1 (xs 0) (xs 3))
  have hn : (0 : ℝ) ≤ torusDist1 (xs 0) (xs 1) + torusDist1 (xs 0) (xs 2) +
      torusDist1 (xs 0) (xs 3) := by positivity
  simpa only [neg_mul] using
    neg_le_neg ((mul_le_mul_of_nonneg_left h hr).trans (mul_le_mul_of_nonneg_right ha hn))

/-- The profile and its stiffness increments, in the same norm as
the matched-level difference (paper lines 3652–3654). -/
public theorem qdiff_profile_norm_bounds (href : GaussianReference.Stmt) :
    ∃ a > (0 : ℝ), ∃ P > (0 : ℝ), ∀ r ∈ Set.Ioc (0 : ℝ) a,
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      norm4 r (quarticProfile b m N ν t) ≤ P * convexExpMass (r / 4) ^ 4 ∧
      norm4 r (fun xs => quarticProfile b m N ν t xs - quarticProfile b m N ν' t xs) ≤
        (P * convexExpMass (r / 4) ^ 4) * |ν - ν'| := by
  obtain ⟨a, ha, P, hP, hp⟩ := coef_quarticProfile_stiffness href
  refine ⟨a, ha, P, hP, fun r hr b _ hb ho N _ hN m t ht ν hν ν' hν' => ⟨?_, ?_⟩⟩
  · apply qdiff_norm_env hr.1 hP.le
    intro xs
    have e : ![xs 0, xs 1, xs 2, xs 3] = xs := by ext j; fin_cases j <;> rfl
    have h := (hp b hb ho N hN m t ht ν hν ν' hν' (xs 0) (xs 1) (xs 2) (xs 3)).1
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left (qdiff_profile_env hr.1.le hr.2 xs) hP.le)
  · rw [mul_right_comm P]
    apply qdiff_norm_env hr.1 (mul_nonneg hP.le (abs_nonneg _))
    intro xs
    have e : ![xs 0, xs 1, xs 2, xs 3] = xs := by ext j; fin_cases j <;> rfl
    have h := (hp b hb ho N hN m t ht ν hν ν' hν' (xs 0) (xs 1) (xs 2) (xs 3)).2
    rw [e, mul_right_comm P] at h
    exact h.trans (mul_le_mul_of_nonneg_left (qdiff_profile_env hr.1.le hr.2 xs)
      (mul_nonneg hP.le (abs_nonneg _)))

/-- The uniform entrywise stiffness comparison of the covariances. -/
public theorem qdiff_covariance_stiffness (href : ReferenceTotals.partRef.Stmt) :
    ∃ K > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      1 ≤ t * (N : ℝ) ^ 2 →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y, |refCov b m N ν t x y - refCov b m N ν' t x y| ≤ K * |ν - ν'| := by
  obtain ⟨_, _, K, hK, h⟩ := href
  refine ⟨K, hK, fun b _ hb ho N _ hN m t ht hsize ν hν ν' hν' x y => ?_⟩
  have H (p : ℝ) (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) := h b hb ho N hN m p hp t ht hsize
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p hp => ((H p hp).2.1 x y).1.hasDerivAt.hasDerivWithinAt)
    (fun p hp => (Real.norm_eq_abs _).trans_le ((H p hp).2.2.2.2.2.2.2.1 x y))
    (convex_Icc (1 / 2 : ℝ) 2) hν' hν

end Phi44.Proofs
