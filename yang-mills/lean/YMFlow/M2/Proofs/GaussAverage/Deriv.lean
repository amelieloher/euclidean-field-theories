module

public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.RM1

/-!
# l.gaussaverage, helper: derivatives along slices

A term which does not depend on a link of the tuple has zero derivative; the derivative is homogeneous
in the directions; terms which agree near a set have the same derivatives; a function of finitely many
links which depends on no link outside `U` is a function of the links of `U`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The projection killing the coordinate `k`. -/
private def killK {j : ℕ} (k : Fin j) : (Fin j → ℝ) →L[ℝ] (Fin j → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.proj k).smulRight (Pi.single k 1)

private theorem killK_apply {j : ℕ} (k : Fin j) (t : Fin j → ℝ) :
    killK k t = t - t k • Pi.single k 1 := rfl

private theorem killK_single {j : ℕ} (k : Fin j) : killK k (Pi.single k 1) = 0 := by
  rw [killK_apply]; simp

/-- **A term which does not depend on the link `e_k` has zero derivative.** -/
theorem dirDeriv_eq_zero_of_not_dep {f : Field ℤ (Lie N) → ℝ} {j : ℕ} (hf : SmoothSlices j f)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (k : Fin j)
    (hk : ¬ DependsOnLink f (es k)) : dirDeriv f A es Xs = 0 := by
  unfold DependsOnLink at hk
  push Not at hk
  have hg : Lib.Taylor.slice f A es Xs = Lib.Taylor.slice f A es Xs ∘ killK k := by
    funext t
    simp only [Function.comp, Lib.Taylor.slice]
    refine hk _ _ fun e' he' => ?_
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, killK_apply, Pi.sub_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · subst hi
      simp [atLink, he']
    · simp [hi]
  have hc : ContDiff ℝ j (Lib.Taylor.slice f A es Xs) := hf j A es Xs
  rw [Lib.Taylor.dirDeriv_eq_slice, hg, (killK k).iteratedFDeriv_comp_right hc 0 le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ContinuousMultilinearMap.map_coord_zero _ k (killK_single k)

/-- A derivative in unit directions is bounded by `dirDerivSup`. -/
theorem enorm_le_dirDerivSup (f : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) {j : ℕ}
    (es : Fin j → Link ℤ) {Ys : Fin j → Lie N} (hY : ∀ i, ‖Ys i‖ ≤ 1) :
    ‖dirDeriv f A es Ys‖ₑ ≤ dirDerivSup f A es :=
  le_iSup₂ (f := fun (Xs : Fin j → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1) => (‖dirDeriv f A es Xs‖₊ : ℝ≥0∞)) Ys hY

/-- The size of the directions. -/
@[expose] def dirSize {j : ℕ} (Xs : Fin j → Lie N) : ℝ := 1 + ∑ i, ‖Xs i‖

theorem one_le_dirSize {j : ℕ} (Xs : Fin j → Lie N) : 1 ≤ dirSize Xs := by
  unfold dirSize
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (Xs i)
  linarith

/-- **A derivative in any directions**: `|D f(A)[X]| ≤ M^j sup`, `M = 1 + Σ|X_i|`. -/
theorem enorm_dirDeriv_le {f : Field ℤ (Lie N) → ℝ} {j : ℕ} (hf : SmoothSlices j f)
    (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    ‖dirDeriv f A es Xs‖ₑ ≤ ENNReal.ofReal (dirSize Xs ^ j) * dirDerivSup f A es := by
  set M := dirSize Xs
  have hM : 1 ≤ M := one_le_dirSize Xs
  have hM0 : 0 < M := by linarith
  have hX : Xs = fun i => M • (M⁻¹ • Xs i) := by
    funext i; rw [smul_smul, mul_inv_cancel₀ hM0.ne', one_smul]
  have hY : ∀ i, ‖M⁻¹ • Xs i‖ ≤ 1 := by
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hM0, inv_mul_le_iff₀ hM0, mul_one]
    have := Finset.single_le_sum (f := fun i => ‖Xs i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    simp only [M, dirSize]; linarith
  rw [hX, Lib.Taylor.dirDeriv_smul hf, enorm_mul, Real.enorm_eq_ofReal (by positivity)]
  exact mul_le_mul_right (enorm_le_dirDerivSup f A es hY) _

/-- Functions which depend only on `U` have the same derivatives at fields which agree on `U`. -/
theorem dirDeriv_congr_of_dep {f : Field ℤ (Lie N) → ℝ} {U : Set (Link ℤ)}
    (hf : ∀ B B' : Field ℤ (Lie N), (∀ e ∈ U, B e = B' e) → f B = f B') {A A' : Field ℤ (Lie N)}
    (hA : ∀ e ∈ U, A e = A' e) {j : ℕ} (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    dirDeriv f A es Xs = dirDeriv f A' es Xs := by
  unfold dirDeriv
  congr 2
  funext t
  refine hf _ _ fun e he => ?_
  simp only [Pi.add_apply, hA e he]

/-- Changing a field on a finite set of links on which `f` does not depend does not change `f`. -/
private theorem eq_of_finset (f : Field ℤ (Lie N) → ℝ) (T : Finset (Link ℤ)) :
    (∀ e ∈ T, ¬ DependsOnLink f e) →
      ∀ B B' : Field ℤ (Lie N), (∀ e ∉ T, B e = B' e) → f B = f B' := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _ B B' h
    have : B = B' := funext fun e => h e (Finset.notMem_empty e)
    rw [this]
  | insert a T ha ih =>
    intro hnd B B' h
    have hnd' : ∀ e ∈ T, ¬ DependsOnLink f e := fun e he => hnd e (Finset.mem_insert_of_mem he)
    set B'' := Function.update B' a (B a)
    have h1 : f B = f B'' := ih hnd' B B'' fun e he => by
      by_cases hea : e = a
      · subst hea; simp [B'']
      · show B e = Function.update B' a (B a) e
        rw [Function.update_of_ne hea]
        exact h e (by simp [hea, he])
    have h2 : f B'' = f B' := by
      have := hnd a (Finset.mem_insert_self a T)
      unfold DependsOnLink at this
      push Not at this
      exact this _ _ fun e he => Function.update_of_ne he _ _
    rw [h1, h2]

/-- **Localisation of a function of finitely many links**: if `f` depends only on the finite set `S` and
on no link outside `U`, then it depends only on `U`. -/
theorem dep_of_finite {f : Field ℤ (Lie N) → ℝ} {S : Finset (Link ℤ)}
    (hS : ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) → f B = f B') {U : Set (Link ℤ)}
    (hU : ∀ e, e ∉ U → ¬ DependsOnLink f e) :
    ∀ B B' : Field ℤ (Lie N), (∀ e ∈ U, B e = B' e) → f B = f B' := by
  classical
  intro B B' h
  set B'' : Field ℤ (Lie N) := fun e => if e ∈ S then B e else B' e
  have h1 : f B = f B'' := hS _ _ fun e he => by simp [B'', he]
  have h2 : f B'' = f B' := by
    refine eq_of_finset f (S.filter fun e => e ∉ U) (fun e he => hU e (Finset.mem_filter.1 he).2)
      _ _ fun e he => ?_
    simp only [Finset.mem_filter, not_and, not_not] at he
    by_cases heS : e ∈ S
    · simp only [B'', if_pos heS]; exact h e (he heS)
    · simp [B'', heS]
  rw [h1, h2]

/-! ## The size of a derivative in the basis -/

/-- `coordDerivMax` of a sum of terms is at most the sum of the sizes of the terms. -/
theorem coordDerivMax_tsum_le {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) {j : ℕ}
    (es : Fin j → Link ℤ) :
    coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) A es Xs) ≤ ∑' i, dirDerivSup (r i) A es := by
  refine iSup_le fun as => ?_
  refine (enorm_tsum_le_tsum_enorm (f := fun i => dirDeriv (r i) A es fun k => lieBasis N (as k))).trans
    (ENNReal.tsum_le_tsum fun i => enorm_le_dirDerivSup _ _ _ fun k => (Lib.SUChart.norm_lieBasis _).le)

end YMFlow.M2.Proofs.GaussAverage
