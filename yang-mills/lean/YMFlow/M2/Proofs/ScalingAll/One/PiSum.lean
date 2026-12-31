module

public import YMFlow.M2.Proofs.ScalingAll.One.CurlF

/-!
# Sums over tuples of products of absolutely summable families
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

theorem cons_prod_eq {R : Type} [CommMonoid R] {β : Type} {l : ℕ} (b : Fin (l + 1) → β → R) (z : β × (Fin l → β)) :
    ∏ s, b s ((Fin.consEquiv fun _ => β) z s) = b 0 z.1 * ∏ s : Fin l, b s.succ (z.2 s) := by
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv]

/-- `Σ_z ∏_s b_s(z_s) = ∏_s Σ_z b_s(z)` for absolutely summable families. -/
theorem pi_prod_tsum {R : Type} [NormedCommRing R] [CompleteSpace R] {β : Type} (l : ℕ) :
    ∀ (b : Fin l → β → R), (∀ s, Summable fun z => ‖b s z‖) →
    Summable (fun z : Fin l → β => ‖∏ s, b s (z s)‖) ∧
      ∑' z : Fin l → β, ∏ s, b s (z s) = ∏ s, ∑' z, b s z := by
  induction l with
  | zero => exact fun b _ => ⟨Summable.of_finite, by simp⟩
  | succ l ih =>
    intro b hb
    obtain ⟨hS, hT⟩ := ih (fun s => b s.succ) (fun s => hb s.succ)
    set E := Fin.consEquiv fun _ : Fin (l + 1) => β
    have e1 : (fun z => ‖∏ s, b s (z s)‖) ∘ E =
        fun z => ‖b 0 z.1 * ∏ s : Fin l, b s.succ (z.2 s)‖ := by
      funext z; simp only [Function.comp_apply, E, cons_prod_eq]
    have e2 : (fun z => ∏ s, b s (z s)) ∘ E = fun z => b 0 z.1 * ∏ s : Fin l, b s.succ (z.2 s) := by
      funext z; simp only [Function.comp_apply, E, cons_prod_eq]
    refine ⟨?_, ?_⟩
    · rw [← E.summable_iff, e1]
      exact Summable.mul_norm (f := b 0) (g := fun z : Fin l → β => ∏ s : Fin l, b s.succ (z s))
        (hb 0) hS
    · have h := E.tsum_eq (fun z => ∏ s, b s (z s))
      rw [← h]
      change ∑' c, ((fun z => ∏ s, b s (z s)) ∘ E) c = _
      rw [e2, ← tsum_mul_tsum_of_summable_norm (f := b 0)
        (g := fun z : Fin l → β => ∏ s : Fin l, b s.succ (z s)) (hb 0) hS, hT, Fin.prod_univ_succ]

end YMFlow.M2.Proofs.ScalingAll
