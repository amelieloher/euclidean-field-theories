module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Proofs.ContractionStep.ExpSurj
import YMFlow.Lib.Misc.Misc02

/-!
# p.contraction: the exact set of links of a function of the field

For a function `r` of the Lie algebra valued fields which depends on the links of a finite set `Y`, the
links `e` with `DependsOnLink r e` form a subset `depSet r Y` of `Y` on which `r` depends. Since `exp` is
onto `SU(N)` (`expSU_surjective`), a function `G` of the group valued fields depends on the links on
which `A ↦ G(exp(sA))` depends (`s ≠ 0`). Translations and constant functions.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem dependsOn_erase {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hY : DependsOn r (Y : Set (Link ℤ))) {e : Link ℤ} (he : ¬ DependsOnLink r e) :
    DependsOn r ((Y.erase e : Finset (Link ℤ)) : Set (Link ℤ)) := by
  intro A A' hAA'
  have h1 : r A = r (Function.update A e (A' e)) := by
    by_contra h
    exact he ⟨A, Function.update A e (A' e), fun e' he' => by simp [Function.update_of_ne he'], h⟩
  rw [h1]
  apply hY
  intro f hf
  by_cases hfe : f = e
  · subst hfe; simp
  · rw [Function.update_of_ne hfe]; exact hAA' f (by simp [hfe, hf])

/-- The links of `Y` on which `r` depends. -/
def depSet (r : Field ℤ (Lie N) → ℝ) (Y : Finset (Link ℤ)) : Finset (Link ℤ) :=
  haveI := Classical.decPred (fun e => DependsOnLink r e)
  Y.filter fun e => DependsOnLink r e

theorem depSet_subset (r : Field ℤ (Lie N) → ℝ) (Y : Finset (Link ℤ)) : depSet r Y ⊆ Y := by
  classical
  unfold depSet
  exact Finset.filter_subset _ _

theorem mem_depSet {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hY : DependsOn r (Y : Set (Link ℤ))) (e : Link ℤ) : e ∈ depSet r Y ↔ DependsOnLink r e := by
  classical
  unfold depSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra heY
  obtain ⟨A, A', hAA', hne⟩ := h
  exact hne (hY A A' fun f hf => hAA' f fun hfe => heY (hfe ▸ hf))

theorem dependsOn_depSet {r : Field ℤ (Lie N) → ℝ} {Y : Finset (Link ℤ)}
    (hY : DependsOn r (Y : Set (Link ℤ))) : DependsOn r ((depSet r Y : Finset (Link ℤ)) : Set (Link ℤ)) := by
  classical
  set S := Y.filter fun e => ¬ DependsOnLink r e
  have key : ∀ S' : Finset (Link ℤ), S' ⊆ S → DependsOn r ((Y \ S' : Finset (Link ℤ)) : Set (Link ℤ)) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => intro _; simpa using hY
    | insert a S' ha ih =>
      intro hsub
      have h1 := ih ((Finset.subset_insert a S').trans hsub)
      have ha' : ¬ DependsOnLink r a := (Finset.mem_filter.1 (hsub (Finset.mem_insert_self a S'))).2
      rw [Finset.sdiff_insert]
      exact dependsOn_erase h1 ha'
  have h := key S le_rfl
  have hEq : Y \ S = depSet r Y := by
    ext e
    simp only [S, depSet, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
    constructor
    · intro h; exact ⟨h.1, h.2 h.1⟩
    · intro h; exact ⟨h.1, fun _ => h.2⟩
  rwa [hEq] at h

/-- A group function depends on the links on which its pull back by `A ↦ exp(sA)` depends. -/
theorem dependsOn_of_exp {G : Field ℤ (SU N) → ℝ} {s : ℝ} (hs : s ≠ 0) {S : Set (Link ℤ)}
    (h : DependsOn (fun A : Field ℤ (Lie N) => G (expField (s • A))) S) : DependsOn G S := by
  intro U U' hUU'
  choose L hL using (expSU_surjective (N := N))
  have hA : ∀ V : Field ℤ (SU N), expField (s • fun e => s⁻¹ • L (V e)) = V := fun V => by
    funext e
    simp only [expField, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hs, one_smul, hL]
  rw [← hA U, ← hA U']
  exact h _ _ fun e he => by simp only [hUU' e he]

theorem translate_zero' {G : Type} (V : Link ℤ → G) : translate 0 V = V := by
  funext e
  simp [translate]

theorem expField_smul_translate (s : ℝ) (y : Pt ℤ) (A : Field ℤ (Lie N)) :
    expField (s • translate y A) = translate y (expField (s • A)) := rfl

theorem dependsOnLink_comp_translate {r : Field ℤ (Lie N) → ℝ} (y : Pt ℤ) (e : Link ℤ) :
    DependsOnLink (fun A => r (translate y A)) e ↔ DependsOnLink r (e.1 - y, e.2) := by
  constructor
  · rintro ⟨A, A', hAA', hne⟩
    refine ⟨translate y A, translate y A', fun f hf => ?_, hne⟩
    show A (f.1 + y, f.2) = A' (f.1 + y, f.2)
    apply hAA'
    intro h
    apply hf
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    refine Prod.ext ?_ h2
    simp only [← h1, add_sub_cancel_right]
  · rintro ⟨A, A', hAA', hne⟩
    refine ⟨translate (-y) A, translate (-y) A', fun f hf => ?_, ?_⟩
    · show A (f.1 + -y, f.2) = A' (f.1 + -y, f.2)
      apply hAA'
      intro h
      apply hf
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      refine Prod.ext ?_ h2
      have : f.1 = e.1 - y + y := by rw [← h1]; abel
      rw [this]; abel
    · simpa only [Lib.Misc.translate_translate, add_neg_cancel, translate_zero'] using hne

/-- The derivatives of order `j ≥ 1` of a constant vanish. -/
theorem dirDeriv_const {j : ℕ} (hj : j ≠ 0) (c : ℝ) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ)
    (Xs : Fin j → Lie N) : dirDeriv (fun _ : Field ℤ (Lie N) => c) A es Xs = 0 := by
  unfold dirDeriv
  rw [iteratedFDeriv_const_of_ne hj]
  rfl

theorem dirDeriv_of_dependsOn_empty {r : Field ℤ (Lie N) → ℝ} (h : DependsOn r (∅ : Set (Link ℤ)))
    {j : ℕ} (hj : j ≠ 0) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv r A es Xs = 0 := by
  have hr : r = fun _ => r 0 := funext fun A => h A 0 (by simp)
  rw [hr]
  exact dirDeriv_const hj _ A es Xs

end YMFlow.M2.Proofs.ContractionStep
