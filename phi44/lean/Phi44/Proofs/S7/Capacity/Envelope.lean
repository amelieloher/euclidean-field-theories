module

public import Phi44.Defs.S7.Capacity
import Phi44.Proofs.S7.Capacity.Weighted
import Mathlib.Tactic.Linarith

/-!
# Exponential envelope estimates for the renewal proof

The weighted oscillation at paper lines 1066–1076 and the conversion
from one-site to two-site envelopes at line 1185.
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem torus_dist_comm {N : ℕ} (x y : TorusSite N) :
    torusDist x y = torusDist y x := by simp only [torusDist, cdist, min_comm]

private theorem envelope_pair_le {N : ℕ} [NeZero N] {a r : ℝ} (hr : 0 ≤ r)
    (ha : 2 * r ≤ a) (w : TorusField N) (hw : ∀ x, 0 ≤ w x) (y z : TorusSite N) :
    env a w ![y] ≤ Real.exp (r * torusDist y z) * env r w ![y, z] := by
  simp only [env, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (capacity_dist_triangle x y z) hr
  have h' := mul_le_mul_of_nonneg_right ha (show 0 ≤ torusDist x y from Real.sqrt_nonneg _)
  linarith only [h, h']

/-- Conversion of the geometric mean of two one-site envelopes into
the two-site envelope in the last step of the entry estimate. -/
public theorem capacity_envelope_geometric_le {N : ℕ} [NeZero N]
    {a r η : ℝ} (hr : 0 ≤ r) (ha : 2 * r ≤ a) (hη : r ≤ η)
    (w : TorusField N) (hw : ∀ x, 0 ≤ w x) (y z : TorusSite N) :
    Real.exp (-η * torusDist y z) * Real.sqrt (env a w ![y] * env a w ![z]) ≤
      env r w ![y, z] := by
  have hnon {k : ℕ} (s : ℝ) (xs : Fin k → TorusSite N) : 0 ≤ env s w xs :=
    sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_pos _).le
  let M := Real.exp (r * torusDist y z) * env r w ![y, z]
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (hnon _ _)
  have hy : env a w ![y] ≤ M := envelope_pair_le hr ha w hw y z
  have hz : env a w ![z] ≤ M := by
    have h := envelope_pair_le hr ha w hw z y
    rw [torus_dist_comm z y] at h
    simpa only [M, env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_comm (torusDist _ z) (torusDist _ y)] using h
  have hroot : Real.sqrt (env a w ![y] * env a w ![z]) ≤ M := (Real.sqrt_le_iff).mpr
    ⟨hM, by simpa only [pow_two] using mul_le_mul hy hz (hnon _ _) hM⟩
  refine (mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le).trans ?_
  dsimp only [M]
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_of_le_one_left (hnon _ _) (Real.exp_le_one_iff.mpr ?_)
  have h := mul_le_mul_of_nonneg_right hη (show 0 ≤ torusDist y z from Real.sqrt_nonneg _)
  linarith only [h]

/-- The exponentially weighted oscillation of a coarse field. -/
@[expose] public noncomputable def capacityOscillation {N : ℕ} [NeZero N]
    (r : ℝ) (h : TorusField N) (y : TorusSite N) : ℝ :=
  Real.sqrt (∑ z, Real.exp (-r * torusDist y z) * (h z - h y) ^ 2)

/-- A row of an exponentially localized kernel acts on the oscillation
around the observation site, as in the deduction of line 1070. -/
public theorem capacity_oscillation_test {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (h K : TorusField N) (y : TorusSite N) (A : ℝ),
      0 ≤ A → (∀ z, |K z| ≤ A * Real.exp (-r * torusDist y z)) →
      |∑ z, K z * (h z - h y)| ≤ C * A * capacityOscillation r h y := by
  obtain ⟨B, hB, hmass⟩ := capacity_exp_mass hr
  refine ⟨Real.sqrt B, Real.sqrt_pos.mpr hB, ?_⟩
  intro N _ h K y A hA hK
  let e (z : TorusSite N) := Real.exp ((-r * torusDist y z) / 2)
  have he (z) : (e z) ^ 2 = Real.exp (-r * torusDist y z) := by
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ∑ z, |K z * (h z - h y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ A * ∑ z, e z * (e z * |h z - h y|) := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      rw [abs_mul, show A * (e z * (e z * |h z - h y|)) =
        (A * e z ^ 2) * |h z - h y| by ring, he]
      exact mul_le_mul_of_nonneg_right (hK z) (abs_nonneg _)
    _ ≤ _ := by
      have hh := Real.sum_mul_le_sqrt_mul_sqrt univ e (fun z => e z * |h z - h y|)
      simp only [mul_pow, he, sq_abs] at hh
      have hs := Real.sqrt_le_sqrt (hmass N y)
      have hh' := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg
        (∑ z, Real.exp (-r * torusDist y z) * (h z - h y) ^ 2))
      exact (mul_le_mul_of_nonneg_left (hh.trans hh') hA).trans_eq (by
        unfold capacityOscillation
        ring)

end Phi44.Proofs
