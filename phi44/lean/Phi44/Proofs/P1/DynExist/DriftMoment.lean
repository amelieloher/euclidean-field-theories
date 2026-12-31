module

public import Phi44.Proofs.P1.DynExist.LimitProps
public import Phi44.Proofs.P1.DynExist.CoreBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Moments of the drift

`(Δa − m a − g a³)(x)² ≤ 3((256 + m²) ∑_{y ∈ N(x)} a_y² + g² ∑_{y∈N(x)} a_y⁶)` for the nine sites `N(x)` read by the drift,
and the resulting second-moment bound for the drift of the torus solutions.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

theorem card_driftNbhd_le (x : Site) : (driftNbhd x).card ≤ 9 := by
  unfold driftNbhd
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 : (Finset.univ.image fun k : Fin 4 => x + unitVec k).card ≤ 4 :=
    (Finset.card_image_le).trans (by simp)
  have h2 : (Finset.univ.image fun k : Fin 4 => x - unitVec k).card ≤ 4 :=
    (Finset.card_image_le).trans (by simp)
  have := Finset.card_union_le (Finset.univ.image fun k : Fin 4 => x + unitVec k)
    (Finset.univ.image fun k : Fin 4 => x - unitVec k)
  omega

theorem sq_add3_le (A B C : ℝ) : (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]

theorem drift_sq_le (m g : ℝ) (a : Field) (x : Site) :
    langevinDrift m g a x ^ 2 ≤
      3 * ((256 + m ^ 2) * ∑ y ∈ driftNbhd x, a y ^ 2 + g ^ 2 * ∑ y ∈ driftNbhd x, a y ^ 6) := by
  have hne : (driftNbhd x).Nonempty := ⟨x, by simp [driftNbhd]⟩
  obtain ⟨K, hKle, y0, hy0, hK⟩ : ∃ K : ℝ, (∀ y ∈ driftNbhd x, |a y| ≤ K) ∧ ∃ y0 ∈ driftNbhd x, K = |a y0| := by
    obtain ⟨y0, hy0, hK⟩ := Finset.exists_mem_eq_sup' hne (fun y => |a y|)
    exact ⟨_, fun y hy => Finset.le_sup' (fun y => |a y|) hy, y0, hy0, hK⟩
  have h := abs_langevinDrift_le m g K a x hKle
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKle x (by simp [driftNbhd]))
  have hK2 : K ^ 2 ≤ ∑ y ∈ driftNbhd x, a y ^ 2 := by
    rw [hK, sq_abs]
    exact Finset.single_le_sum (f := fun y => a y ^ 2) (fun y _ => sq_nonneg _) hy0
  have hK6 : K ^ 6 ≤ ∑ y ∈ driftNbhd x, a y ^ 6 := by
    have : K ^ 6 = a y0 ^ 6 := by
      rw [hK, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
    rw [this]
    exact Finset.single_le_sum (f := fun y => a y ^ 6) (fun y _ => by positivity) hy0
  calc langevinDrift m g a x ^ 2 = |langevinDrift m g a x| ^ 2 := (sq_abs _).symm
    _ ≤ (16 * K + |m| * K + |g| * K ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ ≤ 3 * ((16 * K) ^ 2 + (|m| * K) ^ 2 + (|g| * K ^ 3) ^ 2) := sq_add3_le _ _ _
    _ = 3 * ((256 + m ^ 2) * K ^ 2 + g ^ 2 * K ^ 6) := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    _ ≤ 3 * ((256 + m ^ 2) * ∑ y ∈ driftNbhd x, a y ^ 2 + g ^ 2 * ∑ y ∈ driftNbhd x, a y ^ 6) := by
        have h256 : (0 : ℝ) ≤ 256 + m ^ 2 := add_nonneg (by norm_num) (sq_nonneg m)
        have hA := mul_le_mul_of_nonneg_left hK2 h256
        have hB := mul_le_mul_of_nonneg_left hK6 (sq_nonneg g)
        linarith

end Phi44.Proofs.DynExist
