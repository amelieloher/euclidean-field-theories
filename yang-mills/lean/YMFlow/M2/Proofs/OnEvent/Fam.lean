module

public import YMFlow.M2.Proofs.OnEvent.Dict
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.M2.Statements.Contraction

/-!
# OnEvent: the terms of `S̄` and `𝓡` near a link (09:322-334)

For a family of terms with (e.everyfield): the derivatives at a link `e` depend on the field in the ball of radius `R`
around `e`, up to the tail of (e.everyfield); they are Lipschitz functions of the field.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow
open scoped ENNReal

variable {N : ℕ}

/-! ## The chart of finitely many links -/

/-- The field with the values `y` on `S`. -/
def extL (S : Finset (Link ℤ)) (y : S → Lie N) : Field ℤ (Lie N) := ∑ f : S, atLink f.1 (y f)

theorem extL_apply (S : Finset (Link ℤ)) (y : S → Lie N) (e : Link ℤ) :
    extL S y e = if h : e ∈ S then y ⟨e, h⟩ else 0 := by
  rw [extL, Finset.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨e, h⟩]
    · simp [atLink]
    · intro f _ hf
      have : e ≠ f.1 := fun h' => hf (Subtype.ext h'.symm)
      simp [atLink, this]
    · simp
  · refine Finset.sum_eq_zero fun f _ => ?_
    have : e ≠ f.1 := fun h' => h (h' ▸ f.2)
    simp [atLink, this]

theorem extL_add (S : Finset (Link ℤ)) (y z : S → Lie N) : extL S (y + z) = extL S y + extL S z := by
  funext e; simp only [extL_apply, Pi.add_apply]; split_ifs <;> simp

theorem extL_smul (S : Finset (Link ℤ)) (t : ℝ) (y : S → Lie N) : extL S (t • y) = t • extL S y := by
  funext e; simp only [extL_apply, Pi.smul_apply]; split_ifs <;> simp

theorem extL_sum {κ : Type*} (S : Finset (Link ℤ)) (s : Finset κ) (y : κ → S → Lie N) :
    extL S (∑ k ∈ s, y k) = ∑ k ∈ s, extL S (y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext e; simp [extL_apply]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, extL_add, ih]

theorem extL_single (S : Finset (Link ℤ)) (f : S) (X : Lie N) : extL S (Pi.single f X) = atLink f.1 X := by
  funext e
  rw [extL_apply]
  by_cases h : e ∈ S
  · rw [dif_pos h]
    by_cases he : (⟨e, h⟩ : S) = f
    · subst he; simp [atLink]
    · have : e ≠ f.1 := fun h' => he (Subtype.ext h')
      simp [atLink, he, this]
  · rw [dif_neg h]
    have : e ≠ f.1 := fun h' => h (h' ▸ f.2)
    simp [atLink, this]

/-- The function of the links of `S`. -/
def chart (F : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (S : Finset (Link ℤ)) (y : S → Lie N) : ℝ :=
  F (A + extL S y)

theorem contDiff_chart {F : Field ℤ (Lie N) → ℝ} {n : ℕ} (hF : SmoothSlices n F) (A : Field ℤ (Lie N))
    (S : Finset (Link ℤ)) : ContDiff ℝ n (chart F A S) := by
  set ee := (Fintype.equivFin (S × LieIdx N)).symm
  have h := hF (Fintype.card (S × LieIdx N)) A (fun i => (ee i).1.1) fun i => lieBasis N (ee i).2
  have hT : ContDiff ℝ n fun y : S → Lie N => fun i => inner ℝ (lieBasis N (ee i).2) (y (ee i).1) :=
    contDiff_pi.2 fun i => contDiff_const.inner ℝ (contDiff_apply ℝ (Lie N) (ee i).1)
  have e : chart F A S = (fun t : Fin (Fintype.card (S × LieIdx N)) → ℝ =>
      F (A + ∑ i, t i • atLink (ee i).1.1 (lieBasis N (ee i).2))) ∘
        fun y => fun i => inner ℝ (lieBasis N (ee i).2) (y (ee i).1) := by
    funext y
    simp only [chart, Function.comp]
    congr 2
    rw [Equiv.sum_comp ee fun p => inner ℝ (lieBasis N p.2) (y p.1) • atLink p.1.1 (lieBasis N p.2),
      Fintype.sum_prod_type, extL]
    refine Finset.sum_congr rfl fun f _ => ?_
    conv_lhs => rw [← (lieBasis N).sum_repr' (y f)]
    funext e'
    by_cases he : e' = f.1
    · subst he; simp [atLink, Finset.sum_apply]
    · simp [atLink, he, Finset.sum_apply]
  rw [e]
  exact h.comp hT

/-- The derivatives along slices in the chart. -/
theorem dirDeriv_chart {F : Field ℤ (Lie N) → ℝ} {j : ℕ} (hF : SmoothSlices j F) (A : Field ℤ (Lie N))
    (S : Finset (Link ℤ)) (y : S → Lie N) (es : Fin j → S) (Xs : Fin j → Lie N) :
    dirDeriv F (A + extL S y) (fun i => (es i).1) Xs =
      iteratedFDeriv ℝ j (chart F A S) y fun i => Pi.single (es i) (Xs i) := by
  set T : (Fin j → ℝ) →L[ℝ] (S → Lie N) :=
    ∑ i, (ContinuousLinearMap.proj i : (Fin j → ℝ) →L[ℝ] ℝ).smulRight (Pi.single (es i) (Xs i))
  have hT : ∀ t, T t = ∑ i, t i • Pi.single (es i) (Xs i) := fun t => by simp [T]
  have hT1 : ∀ i, T (Pi.single i 1) = Pi.single (es i) (Xs i) := fun i => by
    rw [hT, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp
  have e : (fun t : Fin j → ℝ => F (A + extL S y + ∑ i, t i • atLink (es i).1 (Xs i))) =
      (fun z => chart F A S (y + z)) ∘ T := by
    funext t
    simp only [Function.comp, chart, hT, extL_add, extL_sum, extL_smul, extL_single, add_assoc]
  have hc : ContDiff ℝ j fun z => chart F A S (y + z) := (contDiff_chart hF A S).comp (contDiff_const.add contDiff_id)
  rw [dirDeriv, e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc 0 le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hT1, map_zero]
  rw [iteratedFDeriv_comp_add_left, add_zero]

/-- Two directions of a derivative may be exchanged. -/
theorem iteratedFDeriv_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {j : ℕ}
    (h : ContDiff ℝ (j + 2 : ℕ) φ) (x a b : E) (w : Fin j → E) :
    iteratedFDeriv ℝ (j + 2) φ x (Fin.cons a (Fin.cons b w)) =
      iteratedFDeriv ℝ (j + 2) φ x (Fin.cons b (Fin.cons a w)) := by
  set G : E → ℝ := fun y => iteratedFDeriv ℝ j φ y w
  have hit : ContDiff ℝ 2 (iteratedFDeriv ℝ j φ) := h.iteratedFDeriv_right (by push_cast; rw [add_comm])
  have hG : ContDiff ℝ 2 G := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ w).contDiff.comp hit
  have e1 : ∀ y c, iteratedFDeriv ℝ (j + 1) φ y (Fin.cons c w) = fderiv ℝ G y c := fun y c => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ w).hasFDerivAt.comp y
      ((hit.differentiable (by norm_num)) y).hasFDerivAt).fderiv
    rw [iteratedFDeriv_succ_apply_left]
    exact (congrArg (fun g : E →L[ℝ] ℝ => g c) this).symm
  have hit1 : ContDiff ℝ 1 (iteratedFDeriv ℝ (j + 1) φ) := h.iteratedFDeriv_right (by push_cast; rw [add_comm, add_assoc]; rfl)
  have hG1 : Differentiable ℝ (fderiv ℝ G) := (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e2 : ∀ c d, iteratedFDeriv ℝ (j + 2) φ x (Fin.cons c (Fin.cons d w)) = fderiv ℝ (fderiv ℝ G) x c d := fun c d => by
    have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => E) ℝ (Fin.cons d w)).hasFDerivAt.comp x
      ((hit1.differentiable (by norm_num)) x).hasFDerivAt).fderiv
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp x (hG1 x).hasFDerivAt).fderiv
    have h3 : (⇑(ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => E) ℝ (Fin.cons d w)) ∘
        iteratedFDeriv ℝ (j + 1) φ) = ⇑(ContinuousLinearMap.apply ℝ ℝ d) ∘ fderiv ℝ G := funext fun y => e1 y d
    rw [h3, h2] at h1
    rw [iteratedFDeriv_succ_apply_left]
    exact (congrArg (fun g : E →L[ℝ] ℝ => g c) h1).symm
  rw [e2, e2]
  exact (hG.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) a b

/-- The derivative of a derivative in the direction of a field supported in `S`. -/
theorem hasDerivAt_dirDeriv {F : Field ℤ (Lie N) → ℝ} {j : ℕ} (hF : SmoothSlices (j + 2) F) (A : Field ℤ (Lie N))
    (S : Finset (Link ℤ)) (v : S → Lie N) (e : Link ℤ) (fs : Fin j → Link ℤ) (Xs : Fin (j + 1) → Lie N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => dirDeriv F (A + t • extL S v) (Fin.cons e fs : Fin (j + 1) → Link ℤ) Xs)
      (∑ f : S, dirDeriv F (A + t • extL S v) (Fin.cons e (Fin.cons f.1 fs) : Fin (j + 2) → Link ℤ)
        (Fin.cons (Xs 0) (Fin.cons (v f) (Fin.tail Xs)))) t := by
  classical
  set S' := S ∪ insert e (univ.image fs)
  have hS : ∀ f : S, f.1 ∈ S' := fun f => mem_union_left _ f.2
  set es : Fin (j + 1) → S' := Fin.cons ⟨e, mem_union_right _ (mem_insert_self _ _)⟩
    fun i => ⟨fs i, mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))⟩
  have hes : (Fin.cons e fs : Fin (j + 1) → Link ℤ) = fun i => (es i).1 := by
    funext i; refine Fin.cases rfl (fun i => ?_) i; simp [es]
  set v' : S' → Lie N := ∑ f : S, Pi.single ⟨f.1, hS f⟩ (v f)
  have hv : extL S v = extL S' v' := by
    simp only [v', extL_sum, extL_single]; rfl
  set w : Fin (j + 1) → S' → Lie N := fun i => Pi.single (es i) (Xs i)
  have hφ := contDiff_chart hF A S'
  have h1 : ∀ t : ℝ, dirDeriv F (A + t • extL S v) (Fin.cons e fs : Fin (j + 1) → Link ℤ) Xs =
      iteratedFDeriv ℝ (j + 1) (chart F A S') (t • v') w := fun t => by
    rw [hes, hv, ← extL_smul]
    exact dirDeriv_chart (fun k A es Xs => (hF k A es Xs).of_le (by exact_mod_cast Nat.le_succ _)) A S' _ es Xs
  have hd : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ (j + 1) (chart F A S') (t • v') w)
      (iteratedFDeriv ℝ (j + 2) (chart F A S') (t • v') (Fin.cons v' w)) t := by
    have a1 : HasFDerivAt (iteratedFDeriv ℝ (j + 1) (chart F A S'))
        (fderiv ℝ (iteratedFDeriv ℝ (j + 1) (chart F A S')) (t • v')) (t • v') :=
      ((hφ.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (j + 1))) _).hasFDerivAt
    have a2 : HasDerivAt (fun t : ℝ => t • v') v' t := by simpa using (hasDerivAt_id t).smul_const v'
    have a3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => S' → Lie N) ℝ w).hasFDerivAt.comp_hasDerivAt t
      (a1.comp_hasDerivAt t a2)
    have e2 : iteratedFDeriv ℝ (j + 2) (chart F A S') (t • v') (Fin.cons v' w) =
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => S' → Lie N) ℝ w
          (fderiv ℝ (iteratedFDeriv ℝ (j + 1) (chart F A S')) (t • v') v') := by
      rw [iteratedFDeriv_succ_apply_left]; rfl
    rw [e2]; exact a3
  have e3 : iteratedFDeriv ℝ (j + 2) (chart F A S') (t • v') (Fin.cons v' w) =
      ∑ f : S, dirDeriv F (A + t • extL S v) (Fin.cons e (Fin.cons f.1 fs) : Fin (j + 2) → Link ℤ)
        (Fin.cons (Xs 0) (Fin.cons (v f) (Fin.tail Xs))) := by
    set D := iteratedFDeriv ℝ (j + 2) (chart F A S') (t • v')
    have l1 : D (Fin.cons v' w) = ∑ f : S, D (Fin.cons (Pi.single ⟨f.1, hS f⟩ (v f)) w) := by
      have := map_sum (D.toContinuousLinearMap (Fin.cons 0 w) 0) (fun f : S => Pi.single ⟨f.1, hS f⟩ (v f)) univ
      simpa only [ContinuousMultilinearMap.toContinuousLinearMap_apply, Fin.update_cons_zero] using this
    rw [l1]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    have l2 : D (Fin.cons (Pi.single ⟨f.1, hS f⟩ (v f)) w) =
        D (Fin.cons (w 0) (Fin.cons (Pi.single ⟨f.1, hS f⟩ (v f)) (Fin.tail w))) := by
      conv_lhs => rw [hw]
      exact iteratedFDeriv_swap hφ _ _ _ _
    rw [l2, hv, ← extL_smul]
    have l3 := dirDeriv_chart (y := t • v') hF A S'
      (Fin.cons (es 0) (Fin.cons ⟨f.1, hS f⟩ (Fin.tail es)) : Fin (j + 2) → S')
      (Fin.cons (Xs 0) (Fin.cons (v f) (Fin.tail Xs)))
    have l4 : (Fin.cons e (Fin.cons f.1 fs) : Fin (j + 2) → Link ℤ) =
        fun i => ((Fin.cons (es 0) (Fin.cons ⟨f.1, hS f⟩ (Fin.tail es)) : Fin (j + 2) → S') i).1 := by
      funext i
      refine Fin.cases rfl (fun i => ?_) i
      refine Fin.cases rfl (fun i => ?_) i
      simp [es]
    rw [l4, l3]
    refine congrArg D (funext fun i => ?_)
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun i => rfl) i
  rw [← e3]
  simp only [h1]
  exact hd

end YMFlow.M2.Proofs.OnEvent
