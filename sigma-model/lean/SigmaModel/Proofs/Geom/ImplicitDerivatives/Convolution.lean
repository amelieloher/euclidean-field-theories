module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exponential contraction estimates for the derivatives in P2:L1053. -/

public section

namespace SigmaModel.ImplicitDerivatives

variable {α : Type*} [Fintype α] [PseudoMetricSpace α]

omit [Fintype α] in
/-- An entrywise bound to each of at most three labels gives a summable
product of exponential weights. -/
theorem star_product {k : ℕ} (hk : 0 < k) (hk3 : k ≤ 3)
    {a C t : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (x : α) (s : Fin k → α)
    (ht : ∀ i, t ≤ C * Real.exp (-a * dist x (s i))) :
    t ≤ C * Real.exp (-(a / 3) * ∑ i, dist x (s i)) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun i => dist x (s i)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hd : ∑ j, dist x (s j) ≤ (k : ℝ) * dist x (s i) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j hj => hi j hj
  have hkr : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hsum : ∑ j, dist x (s j) ≤ 3 * dist x (s i) :=
    hd.trans (mul_le_mul_of_nonneg_right hkr dist_nonneg)
  apply (ht i).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hsum ha]

/-- Contract a tensor with coordinate vectors. Each vector is bounded, and
one vector has exponential decay to the chosen external label. -/
theorem tensor_contract {k : ℕ} (hk : 0 < k) (hk3 : k ≤ 3)
    (x y : α) (i : Fin k) (T : (Fin k → α) → ℝ) (w : Fin k → α → ℝ)
    {a B C N : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hrow : ∀ x : α, ∑ u : α, Real.exp (-(a / 6) * dist x u) ≤ N)
    (hT : ∀ s j, |T s| ≤ C * Real.exp (-a * dist x (s j)))
    (hw : ∀ j u, |w j u| ≤ B)
    (hwy : ∀ u, |w i u| ≤ B * Real.exp (-a * dist u y)) :
    |∑ s : Fin k → α, T s * ∏ j, w j (s j)| ≤
      C * B ^ 3 * N ^ 3 * Real.exp (-(a / 6) * dist x y) := by
  classical
  let K (s : Fin k → α) := ∑ j, dist x (s j)
  have hterm (s : Fin k → α) :
      |T s * ∏ j, w j (s j)| ≤ C * B ^ 3 * Real.exp (-(a / 6) * dist x y) *
        ∏ j, Real.exp (-(a / 6) * dist x (s j)) := by
    have hp : ∏ j, |w j (s j)| ≤ B ^ 3 * Real.exp (-a * dist (s i) y) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      calc
        _ ≤ (∏ j ∈ Finset.univ.erase i, B) * (B * Real.exp (-a * dist (s i) y)) :=
          mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hw j _))
            (hwy _) (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by linarith)
        _ = B ^ k * Real.exp (-a * dist (s i) y) := by
          rw [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hk3) (Real.exp_nonneg _)
    have hs : dist x (s i) ≤ K s :=
      Finset.single_le_sum (f := fun j => dist x (s j)) (fun _ _ => dist_nonneg)
        (Finset.mem_univ i)
    have ht := dist_triangle x (s i) y
    have hexp : -(a / 3) * K s + -a * dist (s i) y ≤
        -(a / 6) * dist x y + -(a / 6) * K s := by
      linarith [mul_le_mul_of_nonneg_left hs ha.le,
        mul_le_mul_of_nonneg_left ht ha.le,
        mul_nonneg ha.le (dist_nonneg (x := s i) (y := y))]
    rw [abs_mul, Finset.abs_prod]
    calc
      _ ≤ (C * Real.exp (-(a / 3) * K s)) *
          (B ^ 3 * Real.exp (-a * dist (s i) y)) :=
        mul_le_mul (star_product hk hk3 ha.le hC x s (hT s)) hp
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = C * B ^ 3 * Real.exp (-(a / 3) * K s + -a * dist (s i) y) := by
        rw [Real.exp_add]; ring
      _ ≤ C * B ^ 3 * Real.exp (-(a / 6) * dist x y + -(a / 6) * K s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = _ := by rw [Real.exp_add, ← Real.exp_sum, Finset.mul_sum]; ring
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun s _ => hterm s).trans
  rw [← Finset.mul_sum]
  have hsum : (∑ s : Fin k → α, ∏ j, Real.exp (-(a / 6) * dist x (s j))) ≤ N ^ 3 := by
    have he : (∑ s : Fin k → α, ∏ j, Real.exp (-(a / 6) * dist x (s j))) =
        ∏ _j : Fin k, ∑ u : α, Real.exp (-(a / 6) * dist x u) := by
      simpa using Finset.sum_prod_piFinset (Finset.univ : Finset α)
        (fun (_ : Fin k) u => Real.exp (-(a / 6) * dist x u))
    rw [he]
    calc
      _ ≤ ∏ _j : Fin k, N :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
          (fun _ _ => hrow x)
      _ = N ^ k := by simp
      _ ≤ N ^ 3 := pow_le_pow_right₀ hN hk3
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end SigmaModel.ImplicitDerivatives
