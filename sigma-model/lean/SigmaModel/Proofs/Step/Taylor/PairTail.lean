module

public import SigmaModel.Defs.Obs.Edges

/-! Exponential tails for products of two root-kernel entries (L2081, L2092). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical

/-- Two exponentially summable entries retain the exponential weight on the sum of
their two distances. This bound also applies to an arbitrary selection of pairs. -/
theorem weighted_pair_tail {J : Type} {c N t : ℝ}
    (a d : J → ℝ) (hc : 0 ≤ c)
    (ha : Summable fun j => Real.exp (c * d j) * |a j|)
    (hN : (∑' j, Real.exp (c * d j) * |a j|) ≤ N)
    (drop : J × J → Prop) (hd : ∀ p, drop p → t ≤ d p.1 + d p.2) :
    let f := fun p : J × J => if drop p then |a p.1 * a p.2| else 0
    Summable f ∧ (∑' p, f p) ≤ N ^ 2 * Real.exp (-c * t) := by
  let b := fun j => Real.exp (c * d j) * |a j|
  have hb (j : J) : 0 ≤ b j := by dsimp [b]; positivity
  have hB : 0 ≤ ∑' j, b j := tsum_nonneg hb
  have hN₀ : 0 ≤ N := hB.trans hN
  let F := fun p : J × J => Real.exp (-c * t) * (b p.1 * b p.2)
  have hF : Summable F := (ha.mul_of_nonneg ha hb hb).mul_left _
  let f := fun p : J × J => if drop p then |a p.1 * a p.2| else 0
  have hf₀ (p : J × J) : 0 ≤ f p := by dsimp [f]; split <;> positivity
  have hle (p : J × J) : f p ≤ F p := by
    by_cases hp : drop p
    · dsimp [F, b, f]
      rw [ite_eq_left hp, abs_mul]
      have he : 1 ≤ Real.exp (-c * t) *
          (Real.exp (c * d p.1) * Real.exp (c * d p.2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (hd p hp) hc]
      calc
        _ ≤ (|a p.1| * |a p.2|) * (Real.exp (-c * t) *
            (Real.exp (c * d p.1) * Real.exp (c * d p.2))) :=
          le_mul_of_one_le_right (by positivity) he
        _ = _ := by ring
    · simp [f, hp, F]
      positivity
  have hf := hF.of_nonneg_of_le hf₀ hle
  refine ⟨hf, (hf.tsum_le_tsum hle hF).trans ?_⟩
  have hp := ha.mul_of_nonneg ha hb hb
  change (∑' p : J × J, Real.exp (-c * t) * (b p.1 * b p.2)) ≤ _
  rw [tsum_mul_left, hp.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right, ← pow_two]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hN 2) (Real.exp_nonneg _)

/-- A finite double sum is bounded by the full sum of a nonnegative pair family. -/
theorem finite_pair_le_tsum {J : Type*} (S : Finset J) (f : J × J → ℝ)
    (hf : Summable f) (h₀ : ∀ p, 0 ≤ f p) :
    (∑ j ∈ S, ∑ k ∈ S, f (j,k)) ≤ ∑' p, f p := by
  calc
    _ = ∑ p ∈ S ×ˢ S, f p := by rw [Finset.sum_product]
    _ ≤ _ := hf.sum_le_tsum _ (fun p _ => h₀ p)

end SigmaModel.ModelTaylorAux
