module

public import YMFlow.M2.Proofs.FixedField.S1.LSmooth

/-!
# l.fixedfield: smoothness along all slices on a torus is smoothness; `A ↦ log U_*(exp A)` is smooth at `0`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε : ℝ}

/-- The coordinates of a torus field in the basis `(e, u_α)`. -/
def coordsT (L : ℕ+) (N : ℕ) :
    Field (Torus L) (Lie N) →L[ℝ] (Fin (Fintype.card (Link (Torus L) × LieIdx N)) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (innerSL ℝ (lieBasis N ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).2)).comp
      (ContinuousLinearMap.proj ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).1)

theorem coordsT_sum {L : ℕ+} (A : Field (Torus L) (Lie N)) :
    ∑ i, coordsT L N A i • atLink ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).1
      (lieBasis N ((Fintype.equivFin (Link (Torus L) × LieIdx N)).symm i).2) = A := by
  set eq := Fintype.equivFin (Link (Torus L) × LieIdx N)
  have h : ∀ i, coordsT L N A i = inner ℝ (lieBasis N (eq.symm i).2) (A (eq.symm i).1) := fun i => by
    simp [coordsT, eq]
  simp only [h]
  rw [Equiv.sum_comp eq.symm (fun p => inner ℝ (lieBasis N p.2) (A p.1) • atLink p.1 (lieBasis N p.2))]
  rw [Fintype.sum_prod_type]
  funext e
  rw [Finset.sum_apply]
  have : ∀ x : Link (Torus L), (∑ α, inner ℝ (lieBasis N α) (A x) • atLink x (lieBasis N α)) e =
      if x = e then A e else 0 := fun x => by
    simp only [Finset.sum_apply, Pi.smul_apply, atLink]
    by_cases hx : x = e
    · subst hx
      simp only [Pi.single_eq_same, if_true]
      exact (lieBasis N).sum_repr' (A x)
    · simp only [Pi.single_eq_of_ne (Ne.symm hx), smul_zero, Finset.sum_const_zero, if_neg hx]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem contDiffAt_of_slices {L : ℕ+} {j : ℕ} {f : Field (Torus L) (Lie N) → ℝ} (h : SmoothSlicesAt j f 0) :
    ContDiffAt ℝ j f 0 := by
  set eq := Fintype.equivFin (Link (Torus L) × LieIdx N)
  have h1 := h _ (fun i => (eq.symm i).1) (fun i => lieBasis N (eq.symm i).2)
  have h1' : ContDiffAt ℝ j (fun t : Fin (Fintype.card (Link (Torus L) × LieIdx N)) → ℝ =>
      f (0 + ∑ i, t i • atLink (eq.symm i).1 (lieBasis N (eq.symm i).2))) (coordsT L N 0) := by
    rw [map_zero]; exact h1
  have h2 := h1'.comp (0 : Field (Torus L) (Lie N)) ((coordsT L N).contDiff (n := (j : WithTop ℕ∞))).contDiffAt
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun A => ?_)
  simp only [Function.comp_apply, zero_add]
  rw [coordsT_sum]

/-- `L(A) = log U_*(exp A)`, link by link. -/
def Lf (K : Construction N ε) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (A : Field (Torus Lc) (Lie N)) :
    Field (Torus (K.fineSide Lc)) (Lie N) := fun e => logSU (Ustar (expField A) e)

theorem contDiffAt_Lf (K : Construction N ε) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hS : ∀ (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (j : ℕ),
      SmoothSlicesAt j (coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1) 0)
    (j : ℕ) : ContDiffAt ℝ j (Lf K Ustar) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have h : (fun A => Lf K Ustar A e) =
      fun A => ∑ α, coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1 A • lieBasis N α := by
    funext A
    have he : expMul A (1 : Field (Torus Lc) (SU N)) = expField A := by
      funext f; simp [expMul, expField]
    simp only [coarseChart, he]
    exact ((lieBasis N).sum_repr' _).symm
  rw [h]
  exact ContDiffAt.sum fun α _ => (contDiffAt_of_slices (hS e α j)).smul contDiffAt_const

end YMFlow.M2.Proofs.FixedField.S1
