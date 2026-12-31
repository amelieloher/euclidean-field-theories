module

public import YMFlow.M2.Proofs.Remainder.PChain2

/-!
# The derivative at a periodic field as a sum over all the lifts

The finite sum of `dirDeriv_periodic_sum` over the choices `r : Fin k → Z` keeps only the choices above the
torus links (the others have a zero direction); these are the tuples of lifts inside `Z`, and the tuples of
lifts with a link outside `Z` give `0`. So the derivative of `g ∘ per` is the sum over all the tuples of lifts,
with finitely many nonzero terms.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- **The derivative of `g ∘ per` is the sum over the lifts** (finitely many nonzero terms). -/
theorem dirDeriv_periodic {n : ℕ} (g : Field ℤ (Lie N) → ℝ) (Z : Finset (Link ℤ))
    (hdep : DependsOn g (Z : Set (Link ℤ))) (hsm : SmoothSlices n g) (A : Field (Torus L) (Lie N))
    {k : ℕ} (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) (hk : k ≤ n) :
    (Function.support fun fs : (∀ l, Lifts L (es l)) =>
      dirDeriv g (periodic L A) (fun l => (fs l).1) Xs).Finite ∧
    dirDeriv (fun A' => g (periodic L A')) A es Xs =
      ∑' fs : (∀ l, Lifts L (es l)), dirDeriv g (periodic L A) (fun l => (fs l).1) Xs := by
  classical
  set D : (∀ l, Lifts L (es l)) → ℝ := fun fs => dirDeriv g (periodic L A) (fun l => (fs l).1) Xs
  let ι : {r : Fin k → Z // ∀ l, projLink L (r l).1 = es l} → (∀ l, Lifts L (es l)) :=
    fun r l => ⟨(r.1 l).1, r.2 l⟩
  have hι : Function.Injective ι := by
    intro r r' h
    apply Subtype.ext
    funext l
    have h2 : (ι r l).1 = (ι r' l).1 := congrArg Subtype.val (congrFun h l)
    exact Subtype.ext h2
  have hsupp : Function.support D ⊆ Set.range ι := by
    intro fs hfs
    by_contra hn
    have : ∃ l, (fs l).1 ∉ Z := by
      by_contra h
      push Not at h
      exact hn ⟨⟨fun l => ⟨(fs l).1, h l⟩, fun l => (fs l).2⟩, rfl⟩
    obtain ⟨l, hl⟩ := this
    exact hfs (dirDeriv_eq_zero_of_not_mem g Z hdep hsm _ _ Xs hk l hl)
  refine ⟨(Set.finite_range ι).subset hsupp, ?_⟩
  rw [dirDeriv_periodic_sum g Z hdep hsm A es Xs hk, ← hι.tsum_eq hsupp, tsum_fintype]
  rw [← Finset.sum_filter_of_ne (p := fun r : Fin k → Z => ∀ l, projLink L (r l).1 = es l)
    fun r _ hr => ?_]
  · rw [Finset.sum_subtype (p := fun r : Fin k → Z => ∀ l, projLink L (r l).1 = es l) _
      (fun r => by simp)]
    refine Finset.sum_congr rfl fun r _ => ?_
    show _ = dirDeriv g (periodic L A) (fun l => (r.1 l).1) Xs
    congr 1
    funext l
    simp only [pDir, if_pos (r.2 l)]
  · by_contra h
    push Not at h
    obtain ⟨l, hl⟩ := h
    exact hr (dirDeriv_eq_zero_of_dir g hsm _ _ _ hk l (by simp only [pDir, if_neg hl]))

end YMFlow.M2.Proofs.Remainder
