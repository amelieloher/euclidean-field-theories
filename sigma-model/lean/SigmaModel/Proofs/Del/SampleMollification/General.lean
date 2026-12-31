module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Two general facts on functions of one variable
Gluing Lipschitz bounds over the unit intervals, and summing bounded increments over an
integer interval. Used for `DelSampleMollification.Stmt`.
-/

public section

namespace SigmaModel.DelSampleMollification

open Set

/-- A Lipschitz bound on every unit interval between integers holds on the line. -/
theorem lipschitzWith_of_unit_intervals {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}
    {K : NNReal} (hf : ∀ m : ℤ, LipschitzOnWith K f (Icc (m : ℝ) (m+1))) :
    LipschitzWith K f := by
  have key : ∀ (k : ℕ) (a b : ℝ), a ≤ b → ⌊b⌋ = ⌊a⌋ + k → dist (f a) (f b) ≤ K*(b-a) := by
    have one : ∀ (m : ℤ) (a b : ℝ), a ∈ Icc (m : ℝ) (m+1) → b ∈ Icc (m : ℝ) (m+1) →
        a ≤ b → dist (f a) (f b) ≤ K*(b-a) := by
      intro m a b ha hb hab
      have h := (hf m).dist_le_mul a ha b hb
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ b-a)] at h
    intro k
    induction k with
    | zero =>
      intro a b hab hk
      rw [Nat.cast_zero, add_zero] at hk
      refine one ⌊a⌋ a b ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩ ?_ hab
      rw [← hk]
      exact ⟨Int.floor_le b, (Int.lt_floor_add_one b).le⟩
    | succ k ih =>
      intro a b hab hk
      set c : ℝ := ((⌊a⌋+1 : ℤ) : ℝ) with hc
      have hac : a ≤ c := by rw [hc]; push_cast; exact (Int.lt_floor_add_one a).le
      have hcb : c ≤ b := Int.le_floor.mp (by omega)
      have hfc : ⌊c⌋ = ⌊a⌋+1 := by rw [hc]; exact Int.floor_intCast _
      have h1 : dist (f a) (f c) ≤ K*(c-a) := by
        refine one ⌊a⌋ a c ⟨Int.floor_le a, (Int.lt_floor_add_one a).le⟩ ?_ hac
        refine ⟨(Int.floor_le a).trans hac, ?_⟩
        rw [hc]
        push_cast
        exact le_rfl
      have h2 := ih c b hcb (by rw [hfc]; omega)
      have := dist_triangle (f a) (f c) (f b)
      linarith
  have le : ∀ a b : ℝ, a ≤ b → dist (f a) (f b) ≤ K*(b-a) := by
    intro a b hab
    have h := Int.floor_mono hab
    exact key (⌊b⌋-⌊a⌋).toNat a b hab (by omega)
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rcases le_total a b with hab | hab
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ b-a)]
    exact le a b hab
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith : (0:ℝ) ≤ a-b)]
    exact le b a hab

/-- Bounded increments on an integer interval bound the difference of two values. -/
theorem norm_sub_le_of_increments {E : Type*} [SeminormedAddCommGroup E] (f : ℤ → E)
    {lo hi : ℤ} {B : ℝ} (hf : ∀ k, lo ≤ k → k < hi → ‖f (k+1) - f k‖ ≤ B) {i j : ℤ}
    (hi1 : lo ≤ i) (hi2 : i ≤ hi) (hj1 : lo ≤ j) (hj2 : j ≤ hi) :
    ‖f j - f i‖ ≤ |(j:ℝ)-i| * B := by
  have key : ∀ a b : ℤ, lo ≤ a → a ≤ b → b ≤ hi → ‖f b - f a‖ ≤ ((b:ℝ)-a) * B := by
    intro a b ha hab
    induction b, hab using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      intro hb
      have h1 := ih (by omega)
      have h2 := hf n (by omega) (by omega)
      have := norm_sub_le_norm_sub_add_norm_sub (f (n+1)) (f n) (f a)
      push_cast
      nlinarith
  rcases le_total i j with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr h))]
    exact key i j hi1 h hj2
  · rw [abs_of_nonpos (sub_nonpos.mpr (Int.cast_le.mpr h)), neg_sub, norm_sub_rev]
    exact key j i hj1 h hi2

end SigmaModel.DelSampleMollification
