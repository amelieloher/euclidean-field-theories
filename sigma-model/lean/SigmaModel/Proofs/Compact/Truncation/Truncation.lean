module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Truncation.RadialSums

/-!
# CompactTruncation (P2:L901–904)
The large-distance and small-chord errors are bounded separately.
-/

public section

open SigmaModel.Compact

namespace SigmaModel

private theorem chord_le_two {R n : ℕ} (q : Config (Site R R) n) (e : Bond R) :
    chord q e ≤ 2 := by
  have h (x : Site R R) : ‖(q x : Amb n)‖ = 1 := by
    simp
  unfold chord
  linarith [norm_sub_le (q e.1 : Amb n) (q e.tip : Amb n), h e.1, h e.tip]

private theorem chord_pow_le_eight {R n : ℕ} (q : Config (Site R R) n) (e : Bond R) :
    chord q e ^ p ≤ 8 := by
  calc
    _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (norm_nonneg _) (chord_le_two q e) (by norm_num [p])
    _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [p])
    _ = _ := by norm_num

theorem CompactTruncation.proof : CompactTruncation.Stmt := by
  refine ⟨128, by norm_num, ?_⟩
  intro d hd n R _ _ _ q x
  obtain ⟨_, _, _, _, _, _, _, _, ha, ha', _, hε, _⟩ := hd
  have hpε : 0 ≤ (2 * d.ε) ^ p := Real.rpow_nonneg (by positivity) _
  let w (j : ℕ) := Real.exp (-d.rate * j)
  let tail (j : ℕ) := if d.rcut < j then w j else 0
  have hw : ∀ j, 0 ≤ w j := fun _ => Real.exp_nonneg _
  have ht : ∀ j, 0 ≤ tail j := by
    intro j
    dsimp [tail]
    split <;> positivity
  obtain ⟨hs, hm⟩ := exp_shell_mass ha ha'
  have hst : Summable fun j : ℕ => ((j : ℝ) + 1) * tail j :=
    hs.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (ht j))
      (fun j => mul_le_mul_of_nonneg_left (by
        dsimp [tail]
        split
        · exact le_rfl
        · exact hw j) (by positivity))
  have htail := bond_radial_sum x tail ht hst
  have hmass := bond_radial_sum x w hw hs
  let E (e : Bond R) := w (bondDistance x e) * chord q e ^ p
  let E₀ (e : Bond R) := if bondDistance x e ≤ d.rcut then
    E e * (1 - d.chordCut.f (chord q e)) else 0
  change 0 ≤ (∑ e, E e) - (∑ e, E₀ e) ∧
    (∑ e, E e) - (∑ e, E₀ e) ≤ _
  rw [← Finset.sum_sub_distrib]
  have hpoint (e : Bond R) :
      0 ≤ E e - E₀ e ∧ E e - E₀ e ≤
        8 * tail (bondDistance x e) + (2 * d.ε) ^ p * w (bondDistance x e) := by
    have hEn : 0 ≤ E e := by
      dsimp [E]
      exact mul_nonneg (hw _) (Real.rpow_nonneg (norm_nonneg _) _)
    obtain ⟨hf₀, hf₁⟩ := d.chordCut.bounds (chord q e)
    by_cases he : bondDistance x e ≤ d.rcut
    · simp only [E₀, he, ite_true, tail, not_lt.mpr he, ite_false, mul_zero, zero_add]
      rw [show E e - E e * (1 - d.chordCut.f (chord q e)) =
        E e * d.chordCut.f (chord q e) by ring]
      refine ⟨mul_nonneg hEn hf₀, ?_⟩
      by_cases hc : 2 * d.ε ≤ chord q e
      · rw [d.chordCut.zero _ hc, mul_zero]
        exact mul_nonneg hpε (hw _)
      · have hb := Real.rpow_le_rpow (norm_nonneg _) (le_of_not_ge hc)
          (by norm_num [p] : 0 ≤ p)
        calc
          _ ≤ E e := mul_le_of_le_one_right hEn hf₁
          _ ≤ _ := by
            dsimp [E]
            rw [mul_comm ((2 * d.ε) ^ p)]
            exact mul_le_mul_of_nonneg_left hb (hw _)
    · simp only [E₀, he, ite_false, sub_zero, tail, lt_of_not_ge he, ite_true]
      refine ⟨hEn, ?_⟩
      have hb := mul_le_mul_of_nonneg_left (chord_pow_le_eight q e) (hw (bondDistance x e))
      dsimp [E]
      linarith [show 0 ≤ (2 * d.ε) ^ p * w (bondDistance x e) by exact mul_nonneg hpε (hw _)]
  refine ⟨Finset.sum_nonneg fun e _ => (hpoint e).1, ?_⟩
  calc
    _ ≤ ∑ e : Bond R, (8 * tail (bondDistance x e) +
        (2 * d.ε) ^ p * w (bondDistance x e)) :=
      Finset.sum_le_sum fun e _ => (hpoint e).2
    _ = 8 * (∑ e : Bond R, tail (bondDistance x e)) +
        (2 * d.ε) ^ p * (∑ e : Bond R, w (bondDistance x e)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 128 * (∑' j : ℕ, ((j : ℝ) + 1) * tail j) +
        (2 * d.ε) ^ p * (16 * (6 * d.rate⁻¹ ^ 2)) := by
      apply add_le_add
      · linarith [mul_le_mul_of_nonneg_left htail (by norm_num : 0 ≤ (8 : ℝ))]
      · exact mul_le_mul_of_nonneg_left
          (hmass.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) hpε
    _ ≤ _ := by
      simp only [tail, w, mul_ite, mul_zero, Nat.cast_add, Nat.cast_one]
      nlinarith [show 0 ≤ (2 * d.ε) ^ p * d.rate⁻¹ ^ 2 by exact mul_nonneg hpε (sq_nonneg _)]

end SigmaModel

