module

public import SigmaModel.Defs.Step.Over
public import SigmaModel.Proofs.Step.NominalFold.Ball

/-! The changes of mask under gathering into the ball (L2010, L2090, L2133). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  (T : Periods G)

/-- When the mask of a larger graph differs from that of a subgraph,
the subgraph satisfies its own short test. -/
theorem gather_mask_bound {u : ℝ} {E X : Finset (EdgeOf G)} (he : E ⊆ X)
    (V : Config G n) {z : 𝕜} {N : ℝ} (hN : 0 ≤ N)
    (hz : T.Short u E V → ‖z‖ ≤ N) :
    ‖(T.short u X V - T.short u E V) * z‖ ≤ N := by
  by_cases h : T.Short u E V
  · by_cases hX : T.Short u X V
    · simpa [Periods.short, h, hX] using hN
    · simpa [Periods.short, h, hX] using hz h
  · have hX : ¬ T.Short u X V := fun hX => h (fun e he' => hX e (he he'))
    simpa [Periods.short, h, hX] using hN

/-- Gathering any family with an anchored short-value bound gives the ball mask change.
Only the smaller short test is needed to evaluate a changed term. -/
theorem gather_budget {M : ℕ} {u t N : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N)
    (F : TermFamily 𝕜 n G) (a : G → Finset G → Finset (EdgeOf G) → ℝ)
    (ha : ∀ o P E, 0 ≤ a o P E)
    (hv : ∀ o P E V, T.Short u E V → ‖F o P E V‖ ≤ a o P E)
    (hb : ∀ o (S : Finset (Finset G × Finset (EdgeOf G))),
      ∑ p ∈ S, Real.exp (t * T.load M p.1) * a o p.1 p.2 ≤ N) :
    ∃ b : G → Finset G → ℝ, (∀ o P, 0 ≤ b o P) ∧
      (∀ o P V, ‖F.gatherChange T M u o P V‖ ≤ b o P) ∧
      ∀ o (S : Finset (Finset G)),
        ∑ P ∈ S, Real.exp (t * T.load M P) * b o P ≤ Real.exp (2 * t) * N := by
  let b (o : G) (P : Finset G) := if P = T.ball M o then N else 0
  refine ⟨b, fun o P => by dsimp [b]; split <;> positivity, ?_, ?_⟩
  · intro o P V
    by_cases hP : P = T.ball M o
    · rw [TermFamily.gatherChange, ite_eq_left hP]
      have h := hb o ((T.ball M o).powerset ×ˢ (T.bondsIn (T.ball M o)).powerset)
      rw [Finset.sum_product] at h
      refine le_trans (norm_sum_le _ _) ?_
      calc
        _ ≤ ∑ Q ∈ (T.ball M o).powerset, ∑ E ∈ (T.bondsIn (T.ball M o)).powerset,
            a o Q E := by
          apply Finset.sum_le_sum
          intro Q _
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun E hE => ?_)
          exact gather_mask_bound T (Finset.mem_powerset.mp hE) V (ha _ _ _) (hv _ _ _ _)
        _ ≤ _ := by
          dsimp [b]
          rw [ite_eq_left hP]
          refine le_trans (Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun E _ => ?_) h
          exact le_mul_of_one_le_left (ha _ _ _) (Real.one_le_exp (by positivity))
    · simp [TermFamily.gatherChange, b, hP]
  · intro o S
    by_cases h : T.ball M o ∈ S
    · rw [Finset.sum_eq_single (T.ball M o)]
      · simp only [b, ite_eq_left rfl]
        apply mul_le_mul_of_nonneg_right _ hN
        apply Real.exp_le_exp.mpr
        have h := Tools.ball_load_le_two T M o
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ht).trans_eq (mul_comm _ _)
      · intro P _ hne
        simp [b, hne]
      · exact fun hh => (hh h).elim
    · rw [Finset.sum_eq_zero (fun P hp => by
        have hne : P ≠ T.ball M o := fun he => h (he ▸ hp)
        simp [b, hne])]
      positivity

end SigmaModel.ChangeBudget

