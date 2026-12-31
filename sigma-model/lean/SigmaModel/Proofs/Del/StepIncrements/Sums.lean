module

public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Proofs.Compact.Increment.Geometry
public import SigmaModel.Proofs.Stiff.HistoryInput.Geometry

/-!
# `DelStepIncrements`: the sums over the labels (p.del.removal, P2:L3718–3724)

Each spin is moved by at most `C` labels and the spins of one label lie in one disk.  So a
bound for each label sums to a bound over the spins (`sum_moved_le`), or over the centres of
the disks (`sum_disk_le`).  `le_weighted` is the arithmetic of the weights `exp (c b (t-1))`.
-/

public section

namespace SigmaModel.DelStepIncrements

open Compact
open scoped ENNReal

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]

/-- A sum over labels of sums over the moved spins, when each spin has at most `C` labels. -/
theorem sum_moved_le (moves : J → Finset X) (C : ℝ)
    (hov : ∀ x, ((Finset.univ.filter fun j => x ∈ moves j).card : ℝ) ≤ C) (S : X → ℝ≥0∞) :
    ∑ j, ∑ x ∈ moves j, S x ≤ ENNReal.ofReal C * ∑ x, S x := by
  have h1 (j : J) : ∑ x ∈ moves j, S x = ∑ x, if x ∈ moves j then S x else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hov x)

/-- A sum over labels of bounds at the centres of their disks, when each spin has at most
`C` labels. -/
theorem sum_disk_le {R : ℕ} [NeZero R] (moves : J → Finset (Site R R)) (radius : ℕ) (C : ℝ)
    (hov : ∀ x, ((Finset.univ.filter fun j => x ∈ moves j).card : ℝ) ≤ C)
    (y : J → Site R R) (hy : ∀ j, ∀ x ∈ moves j, siteDist (y j) x ≤ radius)
    (g : Site R R → ℝ≥0∞) (A : ℝ≥0∞) (M : J → ℝ≥0∞)
    (hM : ∀ j, M j ≤ if (moves j).Nonempty then A * g (y j) else 0) :
    ∑ j, M j ≤ A * ENNReal.ofReal ((2 * radius + 1) ^ 2 * C) * ∑ z, g z := by
  classical
  set F := Finset.univ.filter fun j => (moves j).Nonempty with hF
  have hcard (z : Site R R) : ((F.filter fun j => y j = z).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * radius + 1) ^ 2 * C) := by
    have hsub : (F.filter fun j => y j = z) ⊆
        (ball z radius).biUnion fun x => Finset.univ.filter fun j => x ∈ moves j := by
      intro j hj
      obtain ⟨hjF, hjz⟩ := Finset.mem_filter.mp hj
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hjF).2
      refine Finset.mem_biUnion.mpr ⟨x, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      exact CompactHistoryInput.mem_ball_of_siteDist (hjz ▸ hy j x hx)
    have hC : 0 ≤ C := (Nat.cast_nonneg _).trans (hov z)
    have h : ((F.filter fun j => y j = z).card : ℝ) ≤ (2 * radius + 1) ^ 2 * C := by
      calc ((F.filter fun j => y j = z).card : ℝ)
          ≤ ∑ x ∈ ball z radius, ((Finset.univ.filter fun j => x ∈ moves j).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ ball z radius, C := Finset.sum_le_sum fun x _ => hov x
        _ = (ball z radius).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * radius + 1) ^ 2 * C :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ball_card_le_square z radius) hC
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h
  calc ∑ j, M j ≤ ∑ j, if (moves j).Nonempty then A * g (y j) else 0 :=
        Finset.sum_le_sum fun j _ => hM j
    _ = ∑ j ∈ F, A * g (y j) := (Finset.sum_filter _ _).symm
    _ = ∑ z, ∑ j ∈ F with y j = z, A * g (y j) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ ≤ ∑ z, ENNReal.ofReal ((2 * radius + 1) ^ 2 * C) * (A * g z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2],
          Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (hcard z) _
    _ = A * ENNReal.ofReal ((2 * radius + 1) ^ 2 * C) * ∑ z, g z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring

/-- A cost which decays at the rate `c'` is bounded after multiplication by the weight of a
smaller rate. -/
theorem le_weighted {c c' b B : ℝ} {k : ℕ} (hc : c ≤ c') (hb : 0 ≤ b) (hB : 0 ≤ B)
    {a Z : ℝ≥0∞} (h : a ≤ ENNReal.ofReal (B * Real.exp (-c' * b * k)) * Z) :
    ENNReal.ofReal (Real.exp (c * b * k)) * a ≤ ENNReal.ofReal B * Z := by
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have he : Real.exp (c * b * k) * Real.exp (-c' * b * k) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg hb (Nat.cast_nonneg (α := ℝ) k))
    nlinarith
  calc Real.exp (c * b * k) * (B * Real.exp (-c' * b * k))
      = B * (Real.exp (c * b * k) * Real.exp (-c' * b * k)) := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left he hB
    _ = B := mul_one _

/-- The weight and its inverse cancel. -/
theorem le_of_weighted {x : ℝ} {a M : ℝ≥0∞} (h : ENNReal.ofReal (Real.exp x) * a ≤ M) :
    a ≤ ENNReal.ofReal (Real.exp (-x)) * M := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul]

end SigmaModel.DelStepIncrements
