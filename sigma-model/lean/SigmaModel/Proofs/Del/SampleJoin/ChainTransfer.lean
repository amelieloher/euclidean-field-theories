module

public import SigmaModel.Proofs.Del.SampleJoin.Chain

/-!
# Assembly of sampled edges in DelSampleJoin

Uniform length and piece-count bounds on transferred edges give the bounds
for the concatenated path in P2:L4517–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

theorem ChainWithin.weaken {X : Type*} {V V' : X → Prop} {S S' : ℝ → X → X → Prop}
    {n : ℕ} {l l' : ℝ} {a b : X}
    (h : ChainWithin V S n l a b) (hl : l ≤ l')
    (hv : ∀ x, V x → V' x) (he : ∀ s x y, S s x y → S' s x y) :
    ChainWithin V' S' n l' a b := by
  obtain ⟨f, k, h0, h1, hk, hsum, hV, hS⟩ := h
  exact ⟨f, k, h0, h1, hk, hsum.trans hl, fun i => hv _ (hV i), fun i => he _ _ _ (hS i)⟩

theorem ChainWithin.transfer {X Y : Type*} {V : X → Prop} {S : ℝ → X → X → Prop}
    {V' : Y → Prop} {S' : ℝ → Y → Y → Prop} {n m : ℕ} {len lim : ℝ} {a b : X}
    (h : ChainWithin V S n len a b) (g : X → Y) (hv : ∀ x, V x → V' (g x))
    (he : ∀ s x y, V x → V y → S s x y →
      ∃ m' ≤ m, ChainWithin V' S' m' lim (g x) (g y)) :
    ∃ n' ≤ n * m, ChainWithin V' S' n' ((n : ℝ) * lim) (g a) (g b) := by
  obtain ⟨f, k, h0, h1, hn, hsum, hV, hS⟩ := h
  rw [← h0, ← h1]
  clear h0 h1 hn hsum len a b
  induction n with
  | zero =>
      exact ⟨0, by simp, by simpa using ChainWithin.refl (S := S') (hv _ (hV 0))⟩
  | succ n ih =>
      let f' : Fin (n + 1) → X := f ∘ Fin.castSucc
      let k' : Fin n → ℝ := k ∘ Fin.castSucc
      have hprefix (i : Fin n) : S (k' i) (f' i.castSucc) (f' i.succ) := by
        simpa only [f', k', Function.comp_apply, Fin.succ_castSucc] using hS i.castSucc
      obtain ⟨m₁, hm₁, h₁⟩ := ih f' k' (fun i => hV i.castSucc) hprefix
      obtain ⟨m₂, hm₂, h₂⟩ := he (k (Fin.last n)) (f' (Fin.last n)) (f (Fin.last (n + 1)))
        (hV _) (hV _) (hS (Fin.last n))
      refine ⟨m₁ + m₂, by rw [Nat.succ_mul]; omega, ?_⟩
      simpa only [Nat.cast_succ, add_mul, one_mul, f', Function.comp_apply, Fin.castSucc_zero]
        using h₁.trans h₂

theorem ChainWithin.reverse {X : Type*} {V : X → Prop} {S : ℝ → X → X → Prop}
    {n : ℕ} {l : ℝ} {a b : X} (h : ChainWithin V S n l a b)
    (hs : ∀ s x y, S s x y → S s y x) : ChainWithin V S n l b a := by
  obtain ⟨f, k, h0, h1, hk, hsum, hV, hS⟩ := h
  refine ⟨f ∘ Fin.rev, k ∘ Fin.rev, by simpa only [Function.comp_apply, Fin.rev_zero] using h1,
    by simpa only [Function.comp_apply, Fin.rev_last] using h0, fun i => hk i.rev, ?_,
    fun i => hV i.rev, ?_⟩
  · exact (Equiv.sum_comp Fin.revPerm k).le.trans hsum
  · intro i
    simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ] using
      hs _ _ _ (hS i.rev)

end SigmaModel.DelSampleJoin
