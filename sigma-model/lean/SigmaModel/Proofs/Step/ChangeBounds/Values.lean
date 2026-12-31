module

public import SigmaModel.Proofs.Step.ChangeBounds.Gather
public import SigmaModel.Proofs.Step.ChangeBounds.Folds
public import SigmaModel.Proofs.Exp.LogSmooth.Structural

/-! Nonnegative anchored short-value majorants used in ChangeComponentBounds, L2090–L2135. -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  {T : Periods G} {M : ℕ} {u s : ℝ}

/-- A coefficientwise short-value majorant with a finite weighted anchored budget. -/
structure Values (F : TermFamily 𝕜 n G) (T : Periods G) (M : ℕ) (u s N : ℝ) where
  a : G → Finset G → Finset (EdgeOf G) → ℝ
  nonneg : ∀ o P E, 0 ≤ a o P E
  value : ∀ o P E V, T.Short u E V → ‖F o P E V‖ ≤ a o P E
  budget : ∀ o (S : Finset (Finset G × Finset (EdgeOf G))),
    ∑ p ∈ S, Real.exp (s * T.load M p.1) * a o p.1 p.2 ≤ N

/-- Extract pointwise values from the jet norm. -/
noncomputable def Values.ofNorm {F : TermFamily 𝕜 n G} {r : ℕ} {N : ℝ}
    (q : Config G n) (hq : ∀ e, T.diff q e = 0) (hu : 0 < u)
    (h : F.NormLe T r M u s N) : Values F T M u s N := by
  let a := Classical.choose h
  let ha := Classical.choose_spec h
  refine ⟨a, ?_, ?_, ha.2⟩
  · intro o P E
    exact (norm_nonneg _).trans (LogSmooth.jet_value (ha.1 o P E) hu q (fun e _ => by
      rw [hq, norm_zero]; positivity))
  · intro o P E V hV
    exact LogSmooth.jet_value (ha.1 o P E) hu V
      (fun e he => (hV e he).trans_lt (by linarith))

/-- The difference of two families is bounded on the common short test by the sum of budgets. -/
noncomputable def Values.sub {F H : TermFamily 𝕜 n G} {A B : ℝ}
    (hF : Values F T M u s A) (hH : Values H T M u s B) :
    Values (F - H) T M u s (A + B) := by
  refine ⟨fun o P E => hF.a o P E + hH.a o P E,
    fun o P E => add_nonneg (hF.nonneg ..) (hH.nonneg ..), ?_, ?_⟩
  · intro o P E V hV
    exact (norm_sub_le _ _).trans (add_le_add (hF.value _ _ _ _ hV) (hH.value _ _ _ _ hV))
  · intro o S
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hF.budget o S) (hH.budget o S)

theorem Values.bound_nonneg {F : TermFamily 𝕜 n G} {A : ℝ} (h : Values F T M u s A) :
    0 ≤ A := by simpa using h.budget 0 ∅

/-- Folding preserves a short-value budget even when only values are needed. -/
noncomputable def Values.fold {F : TermFamily 𝕜 n Lattice} {A : ℝ}
    (h : Values F Periods.plane M u s A) (hM : 0 < M) (hs : 0 ≤ s) :
    Values (T.foldTerms F) T M u s A := by
  let hfold := foldTerms_values T hM hs F h.a h.nonneg h.value h.budget
  exact ⟨Classical.choose hfold, (Classical.choose_spec hfold).1,
    (Classical.choose_spec hfold).2.1, (Classical.choose_spec hfold).2.2⟩

/-- A coefficientwise absolute majorant for a family of mask changes. -/
structure Changes (F : ChangeFamily 𝕜 n G) (T : Periods G) (M : ℕ) (s N : ℝ) where
  a : G → Finset G → ℝ
  nonneg : ∀ o P, 0 ≤ a o P
  value : ∀ o P V, ‖F o P V‖ ≤ a o P
  budget : ∀ o (S : Finset (Finset G)),
    ∑ P ∈ S, Real.exp (s * T.load M P) * a o P ≤ N

theorem Changes.bound_nonneg {F : ChangeFamily 𝕜 n G} {A : ℝ} (h : Changes F T M s A) :
    0 ≤ A := by simpa using h.budget 0 ∅

noncomputable def Values.gatherChanges {F : TermFamily 𝕜 n G} {A : ℝ}
    (h : Values F T M u s A) (hs : 0 ≤ s) :
    Changes (F.gatherChange T M u) T M s (Real.exp (2 * s) * A) := by
  let hb := gather_budget T hs h.bound_nonneg F h.a h.nonneg h.value h.budget
  exact ⟨Classical.choose hb, (Classical.choose_spec hb).1,
    (Classical.choose_spec hb).2.1, (Classical.choose_spec hb).2.2⟩

theorem Changes.summable {F : ChangeFamily 𝕜 n G} {A : ℝ} (h : Changes F T M s A)
    (hs : 0 ≤ s) (o : G) : Summable (h.a o) := by
  exact summable_of_sum_le (h.nonneg o) fun S =>
    (Finset.sum_le_sum fun P _ =>
      le_mul_of_one_le_left (h.nonneg o P) (Real.one_le_exp (by positivity))).trans (h.budget o S)

theorem Changes.fold_summable {F : ChangeFamily 𝕜 n Lattice} {A : ℝ}
    (h : Changes F Periods.plane M s A) (hs : 0 ≤ s) (o : G) (P : Finset G) (V : Config G n) :
    Summable fun Q : {Q : Finset Lattice // Q.image T.proj = P} =>
      ‖F (T.lift o) Q.1 (fun x => V (T.proj x))‖ :=
  ((h.summable hs (T.lift o)).subtype _).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => h.value _ _ _)

noncomputable def Changes.fold {F : ChangeFamily 𝕜 n Lattice} {A : ℝ}
    (h : Changes F Periods.plane M s A) (hM : 0 < M) (hs : 0 ≤ s) :
    Changes (T.foldChanges F) T M s A := by
  let hb := foldChanges_budget T hM hs F h.a h.nonneg h.value h.budget
  exact ⟨Classical.choose hb, (Classical.choose_spec hb).1,
    (Classical.choose_spec hb).2.1, (Classical.choose_spec hb).2.2⟩

/-- Taking the sum of mask changes over the anchors in a support gives a site budget. -/
theorem Changes.site {F : ChangeFamily 𝕜 n G} {A t : ℝ}
    (h : Changes F T M (t + 1) A) (hM : 1 ≤ M) :
    ∃ d : Finset G → ℝ, (∀ P V, ‖∑ o ∈ P, F o P V‖ ≤ d P) ∧
      SiteLe T M t id d
        (49 * (M : ℝ)^2 * A *
          (∑' h : ℕ, (1 + (h : ℝ))^2 * Real.exp (-(h : ℝ)))) := by
  refine ⟨fun P => ∑ o ∈ P, h.a o P, ?_,
    anchor_to_site T hM h.bound_nonneg h.a h.nonneg h.budget⟩
  intro P V
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => h.value o P V)

end SigmaModel.ChangeBudget
