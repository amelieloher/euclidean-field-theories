module

public import SigmaModel.Statements.Tilt.Failures

/-!
# `TiltMultiFail`: the reverse iteration over the levels (P2:L5560–5563)

Induction over the levels, adding the smallest one each time. The conditional bound
at that level multiplies the bound for the coarser levels.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- The reverse iteration of P2:L5560–5563. -/
theorem TiltMultiFail.proof : TiltMultiFail.Stmt := by
  intro Ω I _ _ _ J _ _ P _ F b c _ _ _ hstep T
  have key : ∀ s : Finset I, (∀ l ∈ s, ∀ k, l < k → k ∈ s) →
      P {z | ∀ k ∈ s, T k ⊆ F k z} ≤
        ENNReal.ofReal (Real.exp (-c * ∑ l ∈ s, b l*(T l).card)) := by
    intro s
    induction s using Finset.induction_on_min with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hup
      have has : a ∉ s := fun h => (ha a h).false
      have hmem : ∀ k, a < k → k ∈ s := fun k hk =>
        (Finset.mem_insert.mp (hup a (Finset.mem_insert_self a s) k hk)).resolve_left hk.ne'
      have hs : ∀ l ∈ s, ∀ k, l < k → k ∈ s := fun l hl k hk =>
        hmem k ((ha l hl).trans hk)
      have h1 : {z | ∀ k ∈ insert a s, T k ⊆ F k z} =
          {z | ∀ k, a ≤ k → T k ⊆ F k z} := by
        ext z
        refine ⟨fun h k hk => h k ?_, fun h k hk => h k ?_⟩
        · rcases hk.eq_or_lt with rfl | hk
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hmem k hk)
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact le_rfl
          · exact (ha k hk).le
      have h2 : {z | ∀ k, a < k → T k ⊆ F k z} = {z | ∀ k ∈ s, T k ⊆ F k z} := by
        ext z
        exact ⟨fun h k hk => h k (ha k hk), fun h k hk => h k (hmem k hk)⟩
      rw [h1, Finset.sum_insert has, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
      refine (hstep T a).trans (mul_le_mul' le_rfl ?_)
      rw [h2]
      exact ih hs
  simpa using key Finset.univ fun _ _ k _ => Finset.mem_univ k

end SigmaModel
